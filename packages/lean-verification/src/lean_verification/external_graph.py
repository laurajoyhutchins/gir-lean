"""Content identities for resolved compiled external module closures.

Keep the whole-environment identity as a conservative fallback. Shared native
and unclassified artifacts remain common dependencies. Never infer the
external import graph from source text.
"""
from collections import defaultdict
import json
import os
from pathlib import Path
import re
import subprocess

from .external import environment_identity
from .graph import topological_order
from .replay_cache import digest, file_hash, native_executable, native_call

PARTS = (".olean.private", ".olean.server", ".ir.sig", ".olean", ".ir")
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
CORE = {"Init", "Lean", "Std", "Lake"}
BATCH = 96


def classify(artifacts):
    modules, shared = defaultdict(dict), {}
    for key, value in artifacts.items():
        if "/.lake/build/lib/lean/" in key:
            package, relative = key.split("/.lake/build/lib/lean/", 1)
            part = next((p for p in PARTS if relative.endswith(p)), None)
            if part:
                name = relative[:-len(part)].replace("/", ".")
                if NAME.fullmatch(name):
                    modules[(package, name)][part] = value["sha256"]
                    continue
        # Unknown outputs (including native code) are shared inputs.
        # These suffixes are known non-loadable compiler outputs or traces.
        if not key.endswith((".trace", ".hash", ".ilean", ".c", ".setup.json")):
            shared[key] = value["sha256"]
    return modules, shared


def read_headers(root, names, search_paths):
    helper = Path(__file__).resolve().parent / "lean/ExternalImports.lean"
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search_paths)))
    result = {}
    native = native_executable()
    if native is not None:
        rows = native_call(native, dict(operation="compiled-headers", names=names,
                           search_paths=[str(p) for p in search_paths]))
        if set(rows) != set(names):
            raise ValueError("incomplete compiled header coverage")
        return {name: (Path(row["path"]).resolve(), row["imports"]) for name, row in rows.items()}
    for start in range(0, len(names), BATCH):
        batch = names[start:start + BATCH]
        output = subprocess.check_output(
            ["lean", "-DwarningAsError=true", "--run", str(helper), *batch],
            cwd=root, env=env, text=True)
        for line in output.splitlines():
            row = json.loads(line)
            name, imports = row["module"], row["imports"]
            if (name not in batch or name in result
                    or not isinstance(row["path"], str)
                    or not isinstance(imports, list)
                    or not all(isinstance(i, str) for i in imports)):
                raise ValueError("unexpected compiled import header")
            result[name] = (Path(row["path"]).resolve(), imports)
        if not set(batch) <= result.keys():
            raise ValueError("missing compiled import header")
    return result


def resolve(root, name, search_paths, core_lib):
    # Lean 4.36 resolves the FIRST prefix directory or root olean.
    # It does not fall through when a deeper module in that root is missing.
    prefix = name.split(".")[0]
    for base in search_paths:
        if (base / prefix).is_dir() or (base / (prefix + ".olean")).exists():
            path = base / (name.replace(".", "/") + ".olean")
            if not path.is_file() or path.resolve() != path:
                raise ValueError("unresolved or redirected module: " + name)
            if base == core_lib:
                if prefix not in CORE:
                    raise ValueError("unexpected sysroot module: " + name)
                return None, path
            if prefix in CORE:
                raise ValueError("package shadows Lean core: " + name)
            return base.relative_to(root / ".lake/packages").parts[0], path
    raise ValueError("unresolved import: " + name)


def module_identities(root, data, roots, search_paths, core_lib, *, reader=read_headers):
    """Keys for requested roots, cached header facts, and inspected closure size."""
    root, core_lib = Path(root).resolve(), Path(core_lib).resolve()
    search_paths = list(dict.fromkeys([*(Path(p).resolve() for p in search_paths), core_lib]))
    modules, shared = classify(data["artifacts"])
    native = native_executable()
    driver = (file_hash(native) if native is not None else
              file_hash(Path(__file__).resolve().parent / "lean/ExternalImports.lean"))
    context = digest({"context": data["context"], "driver": driver,
                      "search_order": ["lean-sysroot" if p == core_lib else
                          p.relative_to(root / ".lake/packages").as_posix()
                          for p in search_paths], "shared": shared})
    prior = data.get("headers", {})
    if not isinstance(prior, dict):
        prior = {}
    headers, graph, objects, core = {}, {}, {}, set()
    pending = set(roots)
    while pending:
        work, pending = sorted(pending), set()
        misses, expected, header_keys = [], {}, {}
        for name in work:
            if name in graph or name in core:
                continue
            if not NAME.fullmatch(name):
                raise ValueError("unsupported imported module: " + name)
            package, path = resolve(root, name, search_paths, core_lib)
            if package is None:
                core.add(name)
                continue
            parts = modules.get((package, name), {})
            if ".olean" not in parts:
                raise ValueError("missing inventoried object: " + name)
            objects[name] = [package, parts]
            key = digest([data["context"], driver, package, name, parts[".olean"]])
            header_keys[name] = key
            saved = prior.get(key)
            if (isinstance(saved, dict) and isinstance(saved.get("imports"), list)
                    and all(isinstance(i, str) for i in saved["imports"])
                    and saved.get("digest") == digest(saved["imports"])):
                headers[key] = saved
                graph[name] = saved["imports"]
            else:
                misses.append(name)
                expected[name] = path
        if misses:
            found = reader(root, misses, search_paths)
            if set(found) != set(misses):
                raise ValueError("incomplete external header inspection")
            for name in misses:
                path, imports = found[name]
                if path != expected[name]:
                    raise ValueError("Lean resolved an unexpected provider: " + name)
                if not isinstance(imports, list) or not all(isinstance(i, str) for i in imports):
                    raise ValueError("malformed import list")
                headers[header_keys[name]] = {"imports": imports, "digest": digest(imports)}
                graph[name] = imports
        for name in work:
            pending.update(i for i in graph.get(name, []) if i not in graph and i not in core)
    if native is not None:
        keys = native_call(native, dict(operation="closure-identities", context=context,
                           graph=graph, objects=objects, core=sorted(core), roots=roots))
        if set(keys) != set(roots) or any(not re.fullmatch(r"[0-9a-f]{64}", k) for k in keys.values()):
            raise ValueError("native external identity coverage mismatch")
        return keys, headers, len(graph)
    dag = {name: [i for i in imports if i not in core] for name, imports in graph.items()}
    keys = {}
    for name in topological_order(dag):
        keys[name] = digest([context, name, objects[name],
                             [(i, keys[i] if i in keys else "core:" + i)
                              for i in graph[name]]])
    if any(name not in keys for name in roots):
        raise ValueError("external root resolved outside its pinned package")
    return {name: keys[name] for name in roots}, headers, len(graph)


def scoped_identities(root, preparation, search_paths, core_lib, search_order):
    roots = preparation.roots
    try:
        keys, headers, count = module_identities(
            root, preparation.data, roots, search_paths, core_lib)
        preparation.data["headers"] = headers
        preparation.result["identity_mode"] = "module-closure"
        preparation.result["external_modules"] = count
        return keys
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError, KeyError) as exc:
        # Never use incomplete header evidence for selective reuse.
        key = environment_identity(preparation.data, search_order)
        preparation.result["identity_mode"] = "whole-environment"
        preparation.result["identity_reason"] = str(exc)[:400]
        print("External dependency precision unavailable; using whole environment.", flush=True)
        return dict.fromkeys(roots, key)
