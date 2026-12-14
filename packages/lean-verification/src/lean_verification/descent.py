"""Advisory source descent for checked exact aliases; never mutate a checkout."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

from .inspection import NAME
from .resources import lean_command
from .structural import FIELDS, SOURCE


def _run(root, env, *args):
    result = subprocess.run(lean_command(*args, threads=1), cwd=root, env=env,
                            capture_output=True, text=True, timeout=120)
    if result.returncode:
        raise ValueError((result.stdout + result.stderr)[-8000:])
    return result.stdout


def _rank(score):
    if (not isinstance(score, dict) or set(score) != FIELDS
            or any(type(v) is not int or v < 0 for v in score.values())
            or score["tokens"] != score["parser_tokens"] + score["extra_path_units"] - score["projection_dots"]):
        raise ValueError("invalid structural score")
    return (score["tokens"], score["parser_tokens"])


def _compile(root, env, scratch, module, source, target, representative):
    """Freshly compile one module in isolation; use its actual logical name."""
    path = scratch / Path(*module.name.split(".")).with_suffix(".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(source)
    out = path.with_suffix(".olean")
    _run(root, env, f"--root={scratch}", *module.options, "-o", str(out), str(path))
    if not out.is_file():
        raise ValueError("missing compiled candidate")
    probe = scratch / "DescentProbe.lean"
    if probe == path:
        raise ValueError("probe module name collision")
    probe.write_text(f"import Lean\nimport {module.name}\n"
                     f"example : @_root_.{target} = @_root_.{representative} := rfl\n"
                     f"run_cmd do\n  let axs ← Lean.collectAxioms `{target}\n"
                     '  IO.println (Lean.toJson (axs.map Lean.Name.toString)).compress\n',
                     encoding="utf-8")
    probe_env = dict(env, LEAN_PATH=os.pathsep.join([str(scratch), env.get("LEAN_PATH", "")]))
    axioms = json.loads(_run(root, probe_env, f"--root={scratch}", str(probe)))
    if not isinstance(axioms, list) or not all(isinstance(x, str) for x in axioms):
        raise ValueError("invalid axiom report")
    return sorted(set(axioms))


def preview_exact(root, module, source, target, representative, *, search_path):
    """Return a hash-bound edit and local compilation result, not acceptance evidence.

    Both variants use the current imported artifacts and module options. The
    caller must qualify all affected modules before adopting an edit.
    """
    root = Path(root).resolve()
    if any(not NAME.fullmatch(n) for n in (module.name, target, representative)):
        raise ValueError("unsupported Lean name")
    env = dict(os.environ, LEAN_PATH=search_path)
    result = {"module": module.name, "path": module.path.relative_to(root).as_posix(),
              "target": target, "representative": representative,
              "sourceSha256": hashlib.sha256(source).hexdigest(),
              "acceptanceEvidence": False, "heartbeats": "unmeasured"}
    with tempfile.TemporaryDirectory(prefix="lean-exact-descent-") as directory:
        scratch = Path(directory)
        baseline = scratch / "Input.lean"
        baseline.write_bytes(source)
        try:
            row = json.loads(_run(root, env, "--run", str(SOURCE), "--exact-preview",
                                  str(baseline), target, representative))
            if (row.get("target") != target or row.get("representative") != representative
                    or row.get("parseOnly") is not True or row.get("acceptanceEvidence") is not False
                    or row.get("heartbeats") != "unmeasured"):
                raise ValueError("invalid exact preview identity")
            if row.get("status") == "unsupported":
                return {**result, "status": "unsupported", "reason": row["reason"]}
            old, new = _rank(row["before"]), _rank(row["after"])
            if row.get("status") != ("improving" if new < old else "not-improving"):
                raise ValueError("inconsistent structural rank")
            start, stop, replacement = row["startByte"], row["endByte"], row["replacement"]
            if (type(start) is not int or type(stop) is not int or not 0 <= start < stop <= len(source)
                    or not isinstance(replacement, str) or not replacement):
                raise ValueError("invalid source edit")
            edited = source[:start] + replacement.encode("utf-8") + source[stop:]
            edited.decode("utf-8")
            result.update(before=row["before"], after=row["after"], startByte=start, endByte=stop,
                          replacement=replacement, candidateSha256=hashlib.sha256(edited).hexdigest())
            if not new < old:
                return {**result, "status": "not-improving"}
            old_axioms = _compile(root, env, scratch / "before", module, source, target, representative)
            new_axioms = _compile(root, env, scratch / "after", module, edited, target, representative)
            if not set(new_axioms) <= set(old_axioms):
                raise ValueError("replacement adds axiom dependencies")
            return {**result, "status": "module-checked", "beforeAxioms": old_axioms,
                    "afterAxioms": new_axioms, "affectedQualification": "required"}
        except (ValueError, KeyError, TypeError, subprocess.TimeoutExpired) as exc:
            return {**result, "status": "not-verified", "reason": str(exc)[-8000:]}


def previews(root, project, report, limit):
    """Select checked exact aliases from a fresh discovery report, deterministically."""
    if type(limit) is not int or limit <= 0 or not report.get("propose"):
        raise ValueError("source previews require --propose and a positive limit")
    modules = project.qualification_modules()
    search_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                          cwd=root, text=True).strip()
    entries = []
    for group in report["groups"]:
        proposal = group.get("proposal") or {}
        if proposal.get("kind") != "exact-reuse":
            continue
        by_name = {m["name"]: m["module"] for m in group["members"]}
        for row in proposal["replacements"]:
            if row["status"] == "kernel-checked":
                entries.append((by_name[row["target"]], row["target"], row["replacement"]))
    rows = []
    for name, target, representative in sorted(set(entries))[:limit]:
        module = modules[name]
        source = project.read_source(module.path).encode("utf-8")
        rows.append(preview_exact(root, module, source, target, representative, search_path=search_path))
    return {"kind": "advisory-source-descent", "eligible": len(set(entries)), "limit": limit,
            "rows": rows, "acceptanceEvidence": False}
