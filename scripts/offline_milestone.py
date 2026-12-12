#!/usr/bin/env python3
"""Pack and replay a named GIR proof closure without Lake or network access.

External objects are trusted inputs from the pinned qualified package cache;
SHA-256 authenticates the selected bytes against the generated manifest, not
against upstream independently. The compiler must be restored separately.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

PROFILES = {
    'cnf': ['GIRTests.CNF'],
    'abstract-counting': ['GIRTests.AbstractScheme', 'GIRTests.GenericCorrectness'],
    'algebra': ['GIRTests.Algebra'],
    'finite-search': ['GIR.Foundations.FiniteSearch'],
    'exact-leaf': ['GIR.Complexity.Composition.PolyTConcreteLeaf', 'GIRTests.PolyTLeafReduction'],
    'sparsification': ['GIR.Complexity.Composition.PolyTDFSArtifact'],
    'producer-resources': ['GIR.Complexity.Composition.PolyTPreparedDimensions', 'GIRTests.PolyTPreparedResource'],
    'full': ['GIR', 'GIRTests'],
}
SIDECARS = ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig')
EXPECTED_VERSION = '4.34.1'

def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def run(args, env=None, cwd=None):
    result = subprocess.run([str(x) for x in args], env=env, cwd=cwd,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise RuntimeError(f'Command failed ({result.returncode}): {args}\n{result.stdout}')
    return result.stdout

def compiler(lean):
    lean = Path(shutil.which(str(lean)) or lean).resolve()
    version = run([lean, '--version']).strip()
    if not version.startswith(f'Lean (version {EXPECTED_VERSION},') or '5045d0056413266e57c625dcd7c365b10e377c52' not in version:
        raise ValueError(f'Wrong Lean version: {version}')
    return lean, version, Path(run([lean, '--print-prefix']).strip()).resolve()

def module_path(m):
    if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*', m):
        raise ValueError(f'Invalid module: {m}')
    return Path(*m.split('.')).with_suffix('.lean')

def safe_path(base, name):
    p = base / name
    if not p.resolve().is_relative_to(base.resolve()) or Path(name).is_absolute():
        raise ValueError(f'Unsafe path: {name}')
    return p

def pack(a):
    root = a.repo.resolve()
    lean, version, prefix = compiler(a.lean)
    if not re.fullmatch(r'[0-9a-f]{40}', a.revision):
        raise ValueError('Supply a full 40-character source commit')
    origin = 'caller-supplied snapshot'
    if (root / '.git').exists():
        actual = run(['git', '-C', root, 'rev-parse', 'HEAD']).strip()
        if actual != a.revision:
            raise ValueError(f'Source revision mismatch: {actual}')
        run(['git', '-C', root, 'diff', '--quiet', 'HEAD', '--'])
        origin = 'clean tracked Git checkout'
    lm = json.loads((root / 'lake-manifest.json').read_text())
    package_pins = {p['name']: p['rev'] for p in lm['packages']}
    packages = {name: root / lm['packagesDir'] / name for name in package_pins}
    for item in a.package:
        name, path = item.split('=', 1)
        if name not in packages:
            raise ValueError(f'Unpinned package: {name}')
        packages[name] = Path(path).resolve()
    object_roots = {name: path / '.lake/build/lib/lean' for name, path in packages.items()}
    for item in a.objects:
        name, path = item.split('=', 1)
        if name not in object_roots:
            raise ValueError(f'Unpinned object package: {name}')
        object_roots[name] = Path(path).resolve()
    roots = [(root / 'vendor/anthropic', 'local'), (root / 'vendor', 'local'),
             (root / 'research/contract', 'local')] + [(p.resolve(), n) for n,p in packages.items()] + [(root, 'local')]
    env = os.environ.copy()
    env.pop('LEAN_PATH', None)
    env['LEAN_SRC_PATH'] = os.pathsep.join(str(p) for p,_ in roots)
    local_order = []
    external = {}
    used = set()
    tracked = {}
    done, active = set(), set()
    def locate(p):
        for base, owner in roots:
            if p.is_relative_to(base):
                return p.relative_to(base).with_suffix('').as_posix().replace('/', '.'), owner
        raise ValueError(f'Dependency outside pinned source roots: {p}')
    def visit(p):
        p = p.resolve()
        if p.is_relative_to(prefix):
            return  # compiler closure is a separately pinned prerequisite
        if p in done:
            return
        if p in active:
            raise ValueError(f'Import cycle: {p}')
        m, owner = locate(p)
        if owner != 'local' and owner not in used:
            # A source checkout must match Lake's immutable revision.
            actual = run(['git', '-C', packages[owner], 'rev-parse', 'HEAD']).strip()
            if actual != package_pins[owner]:
                raise ValueError(f'{owner}: wrong source revision {actual}')
            run(['git', '-C', packages[owner], 'diff', '--quiet', 'HEAD', '--', '*.lean'])
            tracked[owner] = set(run(['git', '-C', packages[owner], 'ls-tree', '-r', '--name-only', 'HEAD']).splitlines())
            used.add(owner)
        if owner != 'local' and p.relative_to(packages[owner]).as_posix() not in tracked[owner]:
            raise ValueError(f'Untracked dependency source: {p}')
        active.add(p)
        for dep in run([lean, '--src-deps', p], env=env, cwd=root).splitlines():
            q = Path(dep).resolve()
            if not q.is_file():
                raise ValueError(f'Unresolved source dependency: {dep}')
            visit(q)
        active.remove(p)
        done.add(p)
        if owner == 'local':
            local_order.append((m,p))
        else:
            if m in external:
                raise ValueError(f'Duplicate external module: {m}')
            external[m] = (owner,p)
    entries = sorted(set(a.entry or PROFILES[a.profile]))
    for m in entries:
        rel = module_path(m)
        p = next((base/rel for base,owner in roots if owner == 'local' and (base/rel).is_file()), None)
        if p is None:
            raise ValueError(f'Missing entry point: {m}')
        visit(p)
    manifest = {'format':1, 'profile':a.profile, 'entries':entries,
                'revision':a.revision, 'source_origin':origin, 'lean_version':version,
                'packages':{n:package_pins[n] for n in sorted(used)},
                'local_order':[m for m,_ in local_order], 'external':{}, 'files':{}}
    if a.plan_only:
        manifest['external'] = {m: {'package': owner, 'source_sha256': sha(p)}
                                for m, (owner, p) in sorted(external.items())}
        print(json.dumps(manifest, indent=2, sort_keys=True))
        return
    if a.output is None:
        raise ValueError('--output is required when packing')
    dest = a.output.resolve()
    if dest.exists():
        raise ValueError(f'Refusing to overwrite: {dest}')
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='.milestone-', dir=dest.parent) as td:
        tmp = Path(td)
        def copy(src, rel):
            dst = safe_path(tmp, rel)
            if rel in manifest['files']:
                raise ValueError(f'File collision: {rel}')
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src,dst)
            manifest['files'][rel] = sha(dst)
        for m,p in local_order:
            copy(p, 'src/'+module_path(m).as_posix())
        for m,(owner,p) in sorted(external.items()):
            stem = module_path(m).with_suffix('').as_posix()
            base = object_roots[owner]
            if not (base/(stem+'.olean')).is_file():
                raise ValueError(f'Missing compiled dependency: {owner}:{m}')
            files = []
            for ext in SIDECARS:
                obj = base/(stem+ext)
                if obj.is_file():
                    rel = 'objects/'+stem+ext
                    copy(obj,rel)
                    files.append(rel)
            manifest['external'][m] = {'package':owner,'source_sha256':sha(p),'objects':files}
        # Embed the shared inspector; portable replay needs no girtools package.
        from girtools.inspection import render
        audit = tmp/'CheckAxioms.lean'
        audit.write_text(render("axioms", [], manifest['local_order'],
                                template=root/'scripts/girtools/lean/Inspect.lean'))
        manifest['files']['CheckAxioms.lean'] = sha(audit)
        copy(Path(__file__).resolve(),'offline_milestone.py')
        (tmp/'manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
        tmp.rename(dest)
    print(f"Packed {len(local_order)} local modules, {len(external)} external modules; {dest}")

def replay(a):
    root = a.bundle.resolve()
    m = json.loads((root/'manifest.json').read_text())
    lean,version,_ = compiler(a.lean)
    if m['format'] != 1 or m['lean_version'] != version:
        raise ValueError('Compiler or bundle format mismatch')
    expected = set(m['files']) | {'manifest.json'}
    actual = {p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file()}
    if actual != expected:
        raise ValueError(f'Bundle inventory mismatch: {actual ^ expected}')
    for name,digest in m['files'].items():
        p = safe_path(root,name)
        if p.is_symlink() or sha(p) != digest:
            raise ValueError(f'Bundle hash mismatch: {name}')
    for name,r in m['external'].items():
        needed = 'objects/'+module_path(name).with_suffix('.olean').as_posix()
        if needed not in r['objects'] or not set(r['objects']) <= set(m['files']):
            raise ValueError(f'Incomplete object inventory: {name}')
    env = os.environ.copy()
    env.pop('LEAN_SRC_PATH', None)
    with tempfile.TemporaryDirectory(prefix='gir-replay-') as td:
        out = Path(td)
        env['LEAN_PATH'] = os.pathsep.join([str(out),str(root/'objects')])
        for name in m['local_order']:
            rel = module_path(name)
            src = safe_path(root/'src',rel.as_posix())
            obj = out/rel.with_suffix('.olean')
            obj.parent.mkdir(parents=True,exist_ok=True)
            opts = ['-DautoImplicit=false'] if name == 'OAI' or name.startswith('OAI.') else []
            if name.split('.')[0] in {'ToTuring', 'Groundwork', 'StepMachines', 'AnthropicProbe',
                                      'GIRHostSize', 'GIRHostTerminal', 'GIRHostResult',
                                      'GIRSignedFold', 'StepMachineStatements', 'NetworkStatements',
                                      'ThreeSatStatement'}:
                opts = ['-DautoImplicit=false', '-DrelaxedAutoImplicit=false']
            log = run([lean,'-j1',*opts,'-o',obj,rel],env=env,cwd=root/'src')
            print(log,end='')
            if re.search(r'declaration uses .sorry.|\bsorryAx\b|PANIC|invalid index',log):
                raise ValueError(f'Unsafe elaboration: {name}')
            print(f'Checked {name}',flush=True)
        # Fixtures moved out of elaboration by the hosted replay optimization.
        fixture_names = {"GIRTests.Geographic": "runChecks",
                         "GIRTests.PolyTWitness": "GIRTests.PolyTWitness.runChecks"}
        fixtures = [(mod, fn) for mod, fn in fixture_names.items() if mod in m['local_order']]
        if fixtures:
            driver = out/'Fixtures.lean'
            driver.write_text(''.join(f'import {mod}\n' for mod, _ in fixtures) +
                              ''.join(f'#eval {fn}\n' for _, fn in fixtures))
            print(run([lean, '-j1', driver], env=env, cwd=out), end='')
        audit = out/'AuditAxioms.lean'
        audit.write_text(''.join(f'import {name}\n' for name in m['entries'])+(root/'CheckAxioms.lean').read_text())
        print(run([lean,'-j1',audit],env=env,cwd=out),end='')
    print(f"PASS {m['profile']}: {len(m['local_order'])} local modules, {len(m['external'])} external modules")

def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest='command',required=True)
    b = sub.add_parser('pack'); b.add_argument('--repo',type=Path,required=True); b.add_argument('--lean',required=True)
    b.add_argument('--profile',choices=PROFILES,required=True); b.add_argument('--entry',action='append')
    b.add_argument('--revision',required=True,help='Source snapshot identity (caller supplies verified Git commit)')
    b.add_argument('--package',action='append',default=[],metavar='NAME=SOURCE_CHECKOUT')
    b.add_argument('--objects',action='append',default=[],metavar='NAME=COMPILED_OBJECT_ROOT')
    b.add_argument('--plan-only', action='store_true'); b.add_argument('--output',type=Path); b.set_defaults(fn=pack)
    r = sub.add_parser('replay'); r.add_argument('--bundle',type=Path,required=True); r.add_argument('--lean',required=True); r.set_defaults(fn=replay)
    a = p.parse_args(); a.fn(a)

if __name__ == '__main__':
    main()
