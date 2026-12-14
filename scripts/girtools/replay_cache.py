"""Content-addressed stock-kernel replay artifacts (trusted local/CI cache)."""
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile
from .config import CONFIG_NAME, compatibility_key, get, load
from .resources import lean_command
from .metadata import MODULE_RECEIPT_SCHEMA, MODULE_RECEIPT_FILE, cache_identity, fingerprint


def digest(value):
    return fingerprint(value)


def file_hash(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def module_keys(context, records, order):
    keys = {}
    for name in order:
        record = records[name]
        keys[name] = digest([context, name, record, [(d, keys[d]) for d in record['imports'] if d in records]])
    if len(set(keys.values())) != len(keys):
        raise ValueError('module key collision')
    return keys


def snapshot(project, modules, order):
    root = project.root
    def git(*args):
        return subprocess.check_output(['git', *args], cwd=root)
    if os.getenv('GITHUB_ACTIONS') == 'true':
        if git('status', '--porcelain', '--untracked-files=all'):
            raise ValueError('hosted replay requires a clean committed checkout')
    elif git('ls-files', '--others', '--exclude-standard', '-z'):
        raise ValueError('stage new replay inputs or remove untracked files before local replay')
    paths = set(os.fsdecode(p) for p in git('ls-files', '-z').split(b'\0') if p)
    def checked_file(rel):
        path = root / rel
        if rel not in paths or path.is_symlink() or not path.is_file():
            raise ValueError('unsupported or untracked replay input: ' + rel)
        return file_hash(path)
    records = {}
    for name, m in modules.items():
        rel = m.path.relative_to(root).as_posix()
        records[name] = dict(path=rel, source=checked_file(rel), root=m.source_root.relative_to(root).as_posix(),
                             options=list(m.options), imports=list(m.imports))
    # Bind execution inputs. The strictly validated config contributes only
    # its identity-bearing projection, never reviewed operational knobs.
    from .policy import requires_kernel
    module_paths = {r['path'] for r in records.values()}
    inputs = {p: checked_file(p) for p in sorted(paths-module_paths-{CONFIG_NAME})
              if requires_kernel([p], lambda _: ('', '')) or p.startswith(('.github/workflows/', 'blueprint/src/chapters/'))}
    checked_file(CONFIG_NAME)  # still reject untracked, missing or symlink inputs
    inputs[CONFIG_NAME] = compatibility_key(load(root / CONFIG_NAME))
    context = digest(cache_identity("replay", {
        "platform": [platform.system(), platform.machine()],
        "lean": subprocess.check_output(['lean', '--version'], text=True).strip(),
        "environment": {k: v for k, v in os.environ.items()
                        if k.startswith('LEAN_') and k not in {'LEAN_PATH', 'LEAN_SRC_PATH'}},
        "files": inputs, "module_receipt_schema": MODULE_RECEIPT_SCHEMA,
    }))
    return module_keys(context, records, order)


def artifact_files(out, name):
    p = out / (name.replace('.', '/') + '.olean')
    # Lean 4.36 module mode also writes executable IR and its signature.
    return [f for f in (p, p.with_suffix('.olean.private'), p.with_suffix('.olean.server'), p.with_suffix('.ir'), p.with_suffix('.ir.sig')) if f.is_file()]


class ReplayCache:
    def __init__(self, directory, keys, planner, fresh=False, evidence_from=(), history_limit=None):
        self.directory = Path(directory).resolve()
        self.directory.mkdir(parents=True, exist_ok=True)
        self.keys = keys
        if history_limit is None:
            history_limit = get('replay', 'history_limit')
        if history_limit < 0:
            raise ValueError('negative history limit')
        self.history_limit = history_limit
        self.banks = tuple(dict.fromkeys([self.directory, *(Path(p).resolve() for p in evidence_from)]))
        self.receipts = {}
        self.origins = {}
        if not fresh:
            for n in keys:
                for bank in self.banks:
                    if (meta := self.read(n, bank)) is not None:
                        self.receipts[n] = meta
                        self.origins[n] = bank
                        break
        self.valid = set(self.receipts)
        request = json.dumps(dict(required=list(keys.values()), receipts=[keys[n] for n in keys if n in self.valid])) + '\n'
        answer = subprocess.check_output(lean_command('-DwarningAsError=true', '--run', str(planner)), input=request, text=True)
        selected = json.loads(answer)
        missing = {n for n,k in keys.items() if k in selected}
        if selected != [k for n,k in keys.items() if n not in self.valid] or missing != keys.keys()-self.valid:
            raise RuntimeError('Lean planner returned an invalid coverage partition')
        self.missing = missing

    def entry(self, name, bank=None):
        return (self.directory if bank is None else bank) / self.keys[name]

    def read(self, name, bank=None):
        entry = self.entry(name, bank)
        try:
            if entry.is_symlink() or (entry/MODULE_RECEIPT_FILE).is_symlink(): return None
            meta = json.loads((entry/MODULE_RECEIPT_FILE).read_text())
            if (not isinstance(meta, dict) or set(meta) != {'schema', 'key', 'module', 'files'}
                    or type(meta['schema']) is not int or meta['schema'] != MODULE_RECEIPT_SCHEMA):
                return None
            stem = name.rsplit('.',1)[-1]+'.olean'
            allowed = {stem, stem+'.private', stem+'.server', stem.removesuffix('.olean')+'.ir', stem.removesuffix('.olean')+'.ir.sig'}
            files = meta['files']
            if not isinstance(files, dict): return None
            if meta['key'] != self.keys[name] or meta['module'] != name or stem not in files or not set(files)<=allowed:
                return None
            if set(p.name for p in entry.iterdir()) != set(files)|{MODULE_RECEIPT_FILE}: return None
            if any((entry/f).is_symlink() or not (entry/f).is_file() or file_hash(entry/f)!=h for f,h in files.items()): return None
            return files
        except (OSError, ValueError, KeyError, TypeError):
            return None

    def restore(self, name, out):
        files = self.receipts[name]
        dest = (out / name.replace('.', '/')).parent
        dest.mkdir(parents=True, exist_ok=True)
        for f,h in files.items():
            shutil.copyfile(self.entry(name, self.origins[name])/f, dest/f)
            if file_hash(dest/f)!=h: raise RuntimeError('replay artifact changed during restore: '+name)

    def publish(self, out):
        # Called only after all module checks, fixtures, axioms and blueprint pass.
        for name in self.keys:
            if name in self.valid and self.origins[name] == self.directory:
                os.utime(self.entry(name), None)
                continue
            files = artifact_files(out, name)
            if not files or not files[0].name.endswith('.olean'):
                raise RuntimeError('missing replay artifact: '+name)
            with tempfile.TemporaryDirectory(dir=self.directory, prefix='.stage-') as tmp:
                stage = Path(tmp)/'entry'; stage.mkdir()
                for f in files: shutil.copyfile(f, stage/f.name)
                meta = dict(schema=MODULE_RECEIPT_SCHEMA, key=self.keys[name], module=name, files={f.name:file_hash(f) for f in stage.iterdir()})
                (stage/MODULE_RECEIPT_FILE).write_text(json.dumps(meta, sort_keys=True)+'\n')
                target = self.entry(name)
                if target.is_symlink(): target.unlink()
                elif target.exists(): shutil.rmtree(target)
                stage.rename(target)
        # Retain bounded history; never evict current keys or change input banks.
        live = set(self.keys.values())
        historical = []
        for p in self.directory.iterdir():
            if p.name not in live and len(p.name) == 64 and all(c in '0123456789abcdef' for c in p.name):
                if p.is_symlink():
                    p.unlink()
                elif p.is_dir():
                    historical.append(p)
        historical.sort(key=lambda p: (p.stat().st_mtime_ns, p.name), reverse=True)
        for p in historical[self.history_limit:]:
            shutil.rmtree(p)
