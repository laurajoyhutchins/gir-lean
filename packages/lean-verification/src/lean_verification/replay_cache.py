"""Common content-addressed verification evidence and kernel replay planning."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import sys
import shutil
import subprocess
import tempfile

from .graph import reachable
from .certificates import certificate, valid_shape, decode_json, json_bytes, SCHEMA, RECEIPT_FILE


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def file_hash(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def module_keys(context, records, order):
    native = native_executable()
    if native is not None:
        # The external and local graphs use the same content-identity fold.
        # The record already includes all external imports and their keys.
        graph = {name: [d for d in record["imports"] if d in records]
                 for name, record in records.items()}
        keys = native_call(native, dict(operation="closure-identities", context=context,
                            graph=graph, objects=records, core=[], roots=list(order)))
        if set(keys) != set(records) or len(set(keys.values())) != len(keys):
            raise ValueError("native module key coverage or collision")
        return keys
    keys = {}
    for name in order:
        record = records[name]
        keys[name] = digest([context, name, record, [(d, keys[d]) for d in record['imports'] if d in records]])
    if len(set(keys.values())) != len(keys):
        raise ValueError('module key collision')
    return keys


def snapshot(project, modules, order, external_identity=None, *, manifest=None, method="source-replay"):
    if method not in {"source-replay", "lake-compilation"}:
        raise ValueError("unknown qualification method")
    if manifest is None:
        from .input_manifest import InputManifest
        manifest = InputManifest.capture(project.root)
    root = project.root
    if manifest.root != root:
        raise ValueError("input manifest root mismatch")
    records = {}
    for name, m in modules.items():
        rel = m.path.relative_to(root).as_posix()
        if rel not in manifest.tracked:
            raise ValueError("untracked replay module: " + rel)
        records[name] = dict(path=rel, source=manifest.files[rel],
                             root=m.source_root.relative_to(root).as_posix(),
                             options=list(m.options), imports=list(m.imports))
        direct_external = [dep for dep in m.imports if dep not in modules
                           and dep.split('.')[0] not in {'Init', 'Lean', 'Std', 'Lake'}]
        if external_identity is not None and direct_external:
            records[name]['external_imports'] = [
                (dep, external_identity[dep]) for dep in direct_external]
    module_paths = {r['path'] for r in records.values()}
    inputs = manifest.select(manifest.replay - module_paths)
    inputs.update({p: key for p, key in (manifest.replay_overrides or {}).items()
                    if p in inputs})
    context = digest(['lean-replay' if method == 'source-replay' else method,
                      platform.system(), platform.machine(),
                      manifest.environment['lean'], manifest.environment.get('engine'),
                      manifest.environment.get('native_executable'),
                      manifest.environment['lean_environment'], inputs, SCHEMA])
    return module_keys(context, records, order)


def artifact_files(out, name):
    p = out / (name.replace('.', '/') + '.olean')
    # Lean 4.36 module mode also writes executable IR and its signature.
    return [f for f in (p, p.with_suffix('.olean.private'), p.with_suffix('.olean.server'), p.with_suffix('.ir'), p.with_suffix('.ir.sig')) if f.is_file()]


KEY = re.compile(r"[0-9a-f]{64}")


def receipt(key, kind, name, files):
    return certificate(kind, dict(key=key, name=name), dict(files=files))


def valid_receipt(meta, key, kind, name, required, allowed, *, embedded=False):
    fields = {"files", "data"} if embedded else {"files"}
    if not valid_shape(meta, kind, {"key", "name"}, fields):
        return False
    files = meta["evidence"]["files"]
    return (meta["subject"] == {"key": key, "name": name}
            and isinstance(files, dict)
            and required <= files.keys() <= allowed
            and all(isinstance(h, str) and KEY.fullmatch(h) for h in files.values()))


def atomic_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".stage-", delete=False) as stream:
        stage = Path(stream.name)
        stream.write(json_bytes(data))
        stream.flush()
        os.fsync(stream.fileno())
    try:
        stage.replace(path)
    finally:
        stage.unlink(missing_ok=True)


def encode_record(key, kind, name, data):
    return certificate(kind, dict(key=key, name=name),
                       dict(files={"data.json": hashlib.sha256(json_bytes(data)).hexdigest()},
                            data=data))


def decode_record(record, key, kind, name):
    if not valid_receipt(record, key, kind, name, {"data.json"}, {"data.json"},
                         embedded=True):
        return None
    evidence = record["evidence"]
    data = evidence["data"]
    if evidence["files"]["data.json"] != hashlib.sha256(json_bytes(data)).hexdigest():
        return None
    return data

def native_executable():
    value = os.environ.get("LEAN_VERIFICATION_NATIVE")
    return Path(value).resolve(strict=True) if value else None


def native_call(executable, request):
    result = subprocess.run([str(executable)], input=json.dumps(request) + "\n",
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if result.returncode:
        print(result.stderr, end="", file=sys.stderr, flush=True)
        result.check_returncode()
    return decode_json(result.stdout)


def run_command(command, *, cwd, env=None):
    """Execute a checked auxiliary command through the selected backend."""
    native = native_executable()
    if native is None:
        return subprocess.run(command, cwd=cwd, env=env, check=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True).stdout
    result = subprocess.run([str(native)],
                            input=json.dumps(dict(operation="obligation-command",
                                command=str(command[0]), args=list(map(str, command[1:])),
                                cwd=str(cwd))) + "\n", cwd=cwd, env=env,
                            text=True, stdout=subprocess.PIPE)
    result.check_returncode()
    return json.loads(result.stdout)


class EvidenceBank:
    """One receipt format for successful checks, with hashed file payloads.

    Read-only input banks are never modified. The caller publishes only after
    qualification has succeeded, and prunes once with the complete active set.
    """
    def __init__(self, directory, evidence_from=(), history_limit=1024, fresh=False):
        self.directory = Path(directory).resolve()
        self.banks = tuple(dict.fromkeys([self.directory, *(Path(p).resolve() for p in evidence_from)]))
        if history_limit < 0:
            raise ValueError("negative history limit")
        self.history_limit, self.fresh = history_limit, fresh
        self.active = set()
        self.native = native_executable()

    def request(self, operation, key, kind, name, required, allowed, bank=None, **extra):
        return native_call(self.native, dict(operation=operation, key=key, kind=kind,
            name=name, required=sorted(required), allowed=sorted(allowed),
            bank=str(self.directory if bank is None else bank), **extra))

    def entry(self, key, bank=None):
        if not KEY.fullmatch(key):
            raise ValueError("invalid evidence key")
        return (self.directory if bank is None else bank) / key

    def lookup(self, key, kind, name, required, allowed, *, read_output=False):
        self.active.add(key)
        if self.fresh:
            return None
        for bank in self.banks:
            entry = self.entry(key, bank)
            try:
                if self.native is not None:
                    files = self.request("lookup", key, kind, name, required, allowed, bank)
                    if files is None:
                        continue
                    if read_output:
                        data = (entry / "output.txt").read_bytes()
                        if hashlib.sha256(data).hexdigest() != files["output.txt"]:
                            continue
                        return bank, data.decode("utf-8")
                    return bank, files
                path = entry / RECEIPT_FILE
                if entry.is_symlink() or path.is_symlink():
                    continue
                meta = decode_json(path.read_bytes())
                if not valid_receipt(meta, key, kind, name, required, allowed):
                    continue
                files = meta["evidence"]["files"]
                if set(p.name for p in entry.iterdir()) != set(files) | {RECEIPT_FILE}:
                    continue
                if any((entry / f).is_symlink() or not (entry / f).is_file()
                       for f in files):
                    continue
                if read_output:
                    data = (entry / "output.txt").read_bytes()
                    if hashlib.sha256(data).hexdigest() != files["output.txt"]:
                        continue
                    return bank, data.decode("utf-8")
                if any(file_hash(entry / f) != h for f, h in files.items()):
                    continue
                return bank, files
            except (OSError, ValueError, KeyError, TypeError):
                continue
        return None

    def publish(self, key, kind, name, payloads):
        self.active.add(key)
        target = self.entry(key)
        self.directory.mkdir(parents=True, exist_ok=True)
        if self.native is not None:
            # Byte-valued obligations are transported as files, never via shell.
            with tempfile.TemporaryDirectory(prefix="lean-evidence-input-") as tmp:
                paths = {}
                for i, (filename, payload) in enumerate(payloads.items()):
                    if isinstance(payload, bytes):
                        source = Path(tmp) / str(i)
                        source.write_bytes(payload)
                    else:
                        source = payload
                    paths[filename] = str(source.absolute())
                self.request("publish", key, kind, name, payloads.keys(), payloads.keys(),
                             payloads=paths)
            return
        with tempfile.TemporaryDirectory(dir=self.directory, prefix=".stage-") as tmp:
            stage = Path(tmp) / "entry"
            stage.mkdir()
            for filename, payload in payloads.items():
                if filename in {".", "..", RECEIPT_FILE} or Path(filename).name != filename:
                    raise ValueError("invalid evidence payload name")
                dest = stage / filename
                if isinstance(payload, bytes):
                    dest.write_bytes(payload)
                else:
                    if payload.is_symlink() or not payload.is_file():
                        raise ValueError("invalid evidence payload source")
                    shutil.copyfile(payload, dest)
            meta = receipt(key, kind, name, {f.name: file_hash(f) for f in stage.iterdir()})
            atomic_json(stage / RECEIPT_FILE, meta)
            if target.is_symlink():
                target.unlink()
            elif target.is_dir():
                shutil.rmtree(target)
            elif target.exists():
                target.unlink()
            stage.rename(target)

    def prune(self):
        if self.native is not None:
            native_call(self.native, dict(operation="prune", bank=str(self.directory),
                        active=sorted(self.active), history_limit=self.history_limit))
            return
        if not self.directory.exists():
            return
        historical = []
        for path in self.directory.iterdir():
            if KEY.fullmatch(path.name) and path.name not in self.active:
                if path.is_symlink():
                    path.unlink()
                elif path.is_dir():
                    historical.append(path)
        historical.sort(key=lambda p: (p.stat().st_mtime_ns, p.name), reverse=True)
        for path in historical[self.history_limit:]:
            shutil.rmtree(path)


class QualificationTrace:
    """One ordered catalog of observed qualification obligations.

    Keys are already content identities. The trace records prerequisite
    keys, not a new hash scheme or another scheduler. Nodes are registered
    only after the phase providing their outputs has succeeded.
    """
    def __init__(self):
        self.steps = {}
        self.reused = set()
        self.subjects = {}
        self.checked = None

    def add(self, key, deps=(), *, reused=False, kind="obligation", name=None):
        if key in self.steps:
            raise ValueError("duplicate verification obligation key")
        deps = list(dict.fromkeys(deps))
        if not set(deps) <= self.steps.keys():
            raise ValueError("verification prerequisite not established")
        self.steps[key] = deps
        self.subjects[key] = {"kind": kind, "name": name if name is not None else key}
        self.checked = None
        if reused:
            self.reused.add(key)

    def request(self):
        required = list(self.steps)
        return dict(required=required, receipts=[k for k in required if k in self.reused],
                    trace=[dict(key=k, deps=ds) for k, ds in self.steps.items()])

    def certify(self, planner):
        self.checked = None
        request = self.request()
        required = request["required"]
        native = native_executable()
        if native:
            result = subprocess.run([str(native)], input=json.dumps(request) + "\n",
                                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        else:
            from .lean_helper import helper_command
            with helper_command(planner) as (command, env):
                result = subprocess.run(command, env=env, input=json.dumps(request) + "\n",
                                        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            print(result.stdout, end="", flush=True)
            result.check_returncode()
        answer = result.stdout
        selected = json.loads(answer)
        if selected != [k for k in required if k not in self.reused]:
            raise RuntimeError("Lean planner returned an invalid qualification partition")
        self.checked = [
            {"key": k, **self.subjects[k], "prerequisites": list(self.steps[k]),
             "mode": "reused" if k in self.reused else "fresh"}
            for k in required]
        return {"required": len(required), "fresh": len(selected),
                "reused": len(self.reused)}

    def certificate_graph(self, revision, report_inputs):
        """Export the checked graph, never create a second scheduler or trust grant."""
        if self.checked is None:
            raise ValueError("qualification trace has not been checked")
        inputs = list(dict.fromkeys(report_inputs))
        if not set(inputs) <= {row["key"] for row in self.checked}:
            raise ValueError("resource report prerequisite absent from checked trace")
        from copy import deepcopy
        return certificate("qualification-graph", {"revision": revision},
                           {"nodes": deepcopy(self.checked), "report_inputs": inputs})


class ReplayCache:
    def __init__(self, directory, keys, planner, fresh=False, evidence_from=(),
                 history_limit=1024, *, bank=None, trace=None):
        self.bank = bank if bank is not None else EvidenceBank(directory, evidence_from, history_limit, fresh)
        self.keys = keys
        self.receipts, self.origins = {}, {}
        if self.bank.native is not None:
            self.bank.active.update(keys.values())
            if not self.bank.fresh:
                hits = native_call(self.bank.native, dict(operation="lookup-modules",
                                   banks=list(map(str, self.bank.banks)), modules=keys))
                if not set(hits) <= keys.keys():
                    raise ValueError("unexpected native module receipt")
                for name, hit in hits.items():
                    origin = Path(hit["bank"])
                    if origin not in self.bank.banks:
                        raise ValueError("unexpected native evidence origin")
                    self.origins[name], self.receipts[name] = origin, hit["files"]
        else:
            for name, key in keys.items():
                stem = name.rsplit(".", 1)[-1]
                required = {stem + ".olean"}
                allowed = {stem + ext for ext in (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")}
                hit = self.bank.lookup(key, "module", name, required, allowed)
                if hit is not None:
                    self.origins[name], self.receipts[name] = hit
        self.valid = set(self.receipts)
        self.missing = keys.keys() - self.valid
        if trace is None:
            # Standalone cache clients still validate their own coverage.
            local = QualificationTrace()
            for name, key in keys.items():
                local.add(key, reused=name in self.valid, kind="module", name=name)
            local.certify(planner)

    def restore(self, name, out):
        dest = (out / name.replace(".", "/")).parent
        dest.mkdir(parents=True, exist_ok=True)
        if self.bank.native is not None:
            stem = name.rsplit(".", 1)[-1]
            allowed = {stem + ext for ext in (".olean", ".olean.private", ".olean.server",
                                              ".ir", ".ir.sig")}
            self.bank.request("restore", self.keys[name], "module", name, {stem + ".olean"},
                              allowed, self.origins[name], files=self.receipts[name],
                              destination=str(dest.absolute()))
            return
        for filename, checksum in self.receipts[name].items():
            source = self.bank.entry(self.keys[name], self.origins[name]) / filename
            shutil.copyfile(source, dest / filename)
            if file_hash(dest / filename) != checksum:
                raise RuntimeError("replay artifact changed during restore: " + name)

    def publications(self, out):
        """Enumerate pending module payloads without writing evidence."""
        for name, key in self.keys.items():
            if name in self.valid and self.origins[name] == self.bank.directory:
                continue
            files = artifact_files(out, name)
            if not files or not files[0].name.endswith(".olean"):
                raise RuntimeError("missing replay artifact: " + name)
            yield key, "module", name, {f.name: f for f in files}

    def publish(self, out, *, prune=True):
        for name, key in self.keys.items():
            if name in self.valid and self.origins[name] == self.bank.directory:
                os.utime(self.bank.entry(key), None)
                continue
            files = artifact_files(out, name)
            if not files or not files[0].name.endswith(".olean"):
                raise RuntimeError("missing replay artifact: " + name)
            self.bank.publish(key, "module", name, {f.name: f for f in files})
        if prune:
            self.bank.prune()


class Obligations:
    """Non-module checks use exactly the same bank and publication rules."""
    def __init__(self, *, directory=None, evidence_from=(), history_limit=1024,
                 fresh=False, bank=None, trace=None):
        self.bank = bank if bank is not None else EvidenceBank(directory, evidence_from, history_limit, fresh)
        self.trace = trace
        self.pending, self.results, self.objects = {}, {}, {}
        self.result_keys = {}
        self.retained = set()
        self.origins = {}
        self.keys, self.graph, self.out = {}, {}, None

    def bind_objects(self, cache, graph, out):
        if self.out is not None or cache.bank is not self.bank:
            raise ValueError("invalid object binding")
        self.keys, self.graph, self.out = cache.keys, graph, out

    def identity(self, name, roots):
        roots = list(roots)
        closure = sorted(reachable(self.graph, roots))
        for module in closure:
            if module not in self.objects:
                files = artifact_files(self.out, module)
                if not files or not files[0].name.endswith(".olean"):
                    raise ValueError("missing qualified object for obligation: " + module)
                self.objects[module] = {p.name: file_hash(p) for p in files}
        value = {"kind": "obligation", "name": name, "roots": roots,
                 "python": sys.version,
                 "objects": {m: [self.keys[m], self.objects[m]] for m in closure}}
        if self.bank.native is not None:
            return native_call(self.bank.native, dict(operation="identity", value=value))
        return digest(value)

    def run(self, name, roots, check):
        roots = list(roots)
        return self.run_key(name, self.identity(name, roots), check,
                            deps=[self.keys[m] for m in roots])

    def run_input(self, name, inputs, check):
        value = {"kind": "obligation", "name": name, "inputs": inputs}
        key = (native_call(self.bank.native, dict(operation="identity", value=value))
               if self.bank.native is not None else digest(value))
        return self.run_key(name, key, check)

    def run_key(self, name, key, check, deps=()):
        if name in self.results:
            raise ValueError("duplicate auxiliary obligation: " + name)
        hit = self.bank.lookup(key, "obligation", name, {"output.txt"}, {"output.txt"},
                               read_output=True)
        origin, output = hit if hit is not None else (None, None)
        mode = "fresh" if output is None else "reused"
        print(("Checking" if mode == "fresh" else "Reusing") + " obligation: " + name, flush=True)
        if output is None:
            output = check()
            if not isinstance(output, str):
                raise ValueError("expected captured output: " + name)
        self.results[name] = mode
        self.result_keys[name] = key
        if origin == self.bank.directory:
            self.retained.add(key)
        else:
            self.pending[key] = (name, output.encode("utf-8"))
            if origin is not None:
                self.origins[key] = origin
        if self.trace is not None:
            self.trace.add(key, deps, reused=mode == "reused", kind="obligation", name=name)
        return output

    def publish(self):
        for key in self.retained:
            os.utime(self.bank.entry(key), None)
        for key, (name, output) in self.pending.items():
            self.bank.publish(key, "obligation", name, {"output.txt": output})
        self.bank.prune()


def finalize_native(trace, cache, obligations, preparation, out, fresh):
    """Commit the checked transaction in one native call, after re-observation."""
    bank = cache.bank
    retained = set(obligations.retained) | {
        cache.keys[name] for name in cache.valid if cache.origins[name] == bank.directory}
    with tempfile.TemporaryDirectory(prefix="lean-finalize-") as tmp:
        rows = []
        pending = list(cache.publications(out)) + [
            (key, "obligation", name, {"output.txt": output})
            for key, (name, output) in obligations.pending.items()]
        for i, (key, kind, name, payloads) in enumerate(pending):
            paths = {}
            for j, (filename, payload) in enumerate(payloads.items()):
                if isinstance(payload, bytes):
                    source = Path(tmp) / f"{i}-{j}"
                    source.write_bytes(payload)
                else:
                    source = payload
                paths[filename] = str(source.absolute())
            row = dict(bank=str(bank.directory), key=key, kind=kind, name=name,
                       required=sorted(paths), allowed=sorted(paths), payloads=paths)
            origin = cache.origins.get(name) if kind == "module" else obligations.origins.get(key)
            if origin is not None:
                row["origin"] = str(origin)
            rows.append(row)
        result = native_call(bank.native, dict(operation="finalize", **trace.request(),
                             fresh=fresh, bank=str(bank.directory), publications=rows,
                             retained=sorted(retained), bank_keys=sorted(bank.active),
                             preparation=dict(
                                 path=str(preparation.path.absolute()), data=preparation.data)))
    bank.prune()
    return result
