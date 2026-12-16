"""Advisory source descent for checked exact aliases; never mutate a checkout."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

from .baseline_pool import compile_baseline
from .inspection import NAME
from .resources import lean_command
from .scoring_session import evaluate_jobs, score_reply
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


def check_alias(root, env, scratch, module, target, representative):
    """Check the alias against the actual imported artifacts, not pretty text."""
    if any(not NAME.fullmatch(n) for n in (module, target, representative)):
        raise ValueError("unsupported Lean name")
    scratch.mkdir(parents=True, exist_ok=True)
    probe = scratch / "DescentProbe.lean"
    if probe.exists():
        raise ValueError("probe path collision")
    probe.write_text(f"import Lean\nimport {module}\n"
                     f"example : @_root_.{target} = @_root_.{representative} := rfl\n"
                     f"run_cmd do\n  let env ← Lean.getEnv\n"
                     f'  let some ti := env.getModuleIdxFor? `{target} | throwError "target owner missing"\n'
                     f'  let some ri := env.getModuleIdxFor? `{representative} | throwError "representative owner missing"\n'
                     f"  let axs ← Lean.collectAxioms `{target}\n"
                     '  IO.println (Lean.Json.mkObj [("targetModule", Lean.toJson (env.header.moduleNames[ti.toNat]!.toString)), '
                     '("representativeModule", Lean.toJson (env.header.moduleNames[ri.toNat]!.toString)), '
                     '("axioms", Lean.toJson (axs.map Lean.Name.toString))]).compress\n',
                     encoding="utf-8")
    row = json.loads(_run(root, env, f"--root={scratch}", str(probe)))
    if (row.get("targetModule") != module or not isinstance(row.get("representativeModule"), str)
            or row["representativeModule"] == module or not isinstance(row.get("axioms"), list)
            or not all(isinstance(x, str) for x in row["axioms"])):
        raise ValueError("invalid alias owner or axiom report")
    return {**row, "axioms": sorted(set(row["axioms"]))}


def score_source(root, env, source):
    """Measure the existing source metric in the qualified import environment."""
    report = json.loads(_run(root, env, "--run", str(SOURCE), str(source)))
    rows = report.get("rows")
    if (report.get("normalization") != "selector-normalized-v2"
            or report.get("parseOnly") is not True or not isinstance(rows, list)
            or len(rows) != 1 or rows[0].get("file") != str(source)):
        raise ValueError("invalid qualified structural observation")
    score = rows[0]["score"]
    _rank(score)
    return score


def compile_variant(root, env, scratch, module, source):
    """Freshly compile one module in isolation; use its actual logical name."""
    path = scratch / Path(*module.name.split(".")).with_suffix(".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(source)
    out = path.with_suffix(".olean")
    _run(root, env, f"--root={scratch}", *module.options, "-o", str(out), str(path))
    if not out.is_file():
        raise ValueError("missing compiled candidate")


def _compile(root, env, scratch, module, source, target, representative, *, baseline=None):
    if baseline is None:
        compile_variant(root, env, scratch, module, source)
    else:
        compile_baseline(baseline, compile_variant, root, env, scratch, module, source)
    probe_env = dict(env, LEAN_PATH=os.pathsep.join([str(scratch), env.get("LEAN_PATH", "")]))
    return check_alias(root, probe_env, scratch / "probe", module.name, target, representative)["axioms"]


def _body_job(root, module, source, kind, identity, request, check, *, search_path, score_only, benchmark=None):
    """Return a hash-bound edit and local compilation result, not acceptance evidence.

    Both variants use the current imported artifacts and module options. The
    caller must qualify all affected modules before adopting an edit.
    """
    root = Path(root).resolve()
    if any(not NAME.fullmatch(n) for n in (module.name, *identity.values())):
        raise ValueError("unsupported Lean name")
    env = dict(os.environ, LEAN_PATH=search_path)
    result = {"module": module.name, "path": module.path.relative_to(root).as_posix(),
              "kind": kind, **identity,
              "sourceSha256": hashlib.sha256(source).hexdigest(),
              "acceptanceEvidence": False, "heartbeats": "unmeasured"}
    with tempfile.TemporaryDirectory(prefix="lean-body-descent-") as directory:
        scratch = Path(directory)
        baseline = scratch / "Input.lean"
        baseline.write_bytes(source)
        try:
            replies = yield [(module.name, request(str(baseline)))]
            row = score_reply(replies[0])
            if (any(row.get(k) != v for k, v in identity.items())
                    or row.get("parseOnly") is not True or row.get("acceptanceEvidence") is not False
                    or row.get("heartbeats") != "unmeasured"):
                raise ValueError("invalid body preview identity")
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
            if benchmark is not None:
                from .runtime_benchmark import validate_spec
                if kind != "rewrite" or not score_only or validate_spec(benchmark)["module"] != module.name:
                    raise ValueError("runtime preview requires a qualified rewrite of the benchmark module")
                if edited == source:
                    return {**result, "status": "not-improving"}
                return {**result, "status": "scored-benchmark", "benchmark": benchmark,
                        "affectedQualification": "required"}
            if not new < old:
                return {**result, "status": "not-improving"}
            if score_only:
                return {**result, "status": "scored-improving", "affectedQualification": "required"}
            proof = check(root, env, scratch, module, source, edited, replies)
            return {**result, **proof, "status": "module-checked", "affectedQualification": "required"}
        except (OSError, ValueError, KeyError, TypeError, subprocess.TimeoutExpired) as exc:
            return {**result, "status": "not-verified", "reason": str(exc)[-8000:]}


def _exact_job(root, module, source, target, representative, *, search_path, score_only=False):
    def check(root, env, scratch, module, source, edited, replies):
        old_axioms = _compile(root, env, scratch / "before", module, source, target, representative,
                              baseline=replies)
        new_axioms = _compile(root, env, scratch / "after", module, edited, target, representative)
        if not set(new_axioms) <= set(old_axioms):
            raise ValueError("replacement adds axiom dependencies")
        return {"beforeAxioms": old_axioms, "afterAxioms": new_axioms}
    return _body_job(root, module, source, "exact", {"target": target, "representative": representative},
                     lambda path: ("--exact-preview", path, target, representative), check,
                     search_path=search_path, score_only=score_only)


def preview_exact(root, module, source, target, representative, *, search_path, session=None):
    return evaluate_jobs(root, search_path, [_exact_job(root, module, source, target, representative,
                                                       search_path=search_path)], session=session)[0]


def exact_jobs(root, project, report, limit, *, search_path, score_only=False):
    """Select checked exact aliases from a fresh discovery report, deterministically."""
    if type(limit) is not int or limit <= 0 or not report.get("propose"):
        raise ValueError("source previews require --propose and a positive limit")
    modules = project.qualification_modules()
    entries = []
    for group in report["groups"]:
        proposal = group.get("proposal") or {}
        if proposal.get("kind") != "exact-reuse":
            continue
        by_name = {m["name"]: m["module"] for m in group["members"]}
        for row in proposal["replacements"]:
            if row["status"] == "kernel-checked":
                entries.append((by_name[row["target"]], row["target"], row["replacement"]))
    jobs = []
    for name, target, representative in sorted(set(entries))[:limit]:
        module = modules[name]
        source = project.read_source(module.path).encode("utf-8")
        jobs.append(_exact_job(root, module, source, target, representative,
                               search_path=search_path, score_only=score_only))
    return len(set(entries)), jobs


def previews(root, project, report, limit, *, search_path=None, session=None):
    if search_path is None:
        search_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                              cwd=root, text=True).strip()
    eligible, jobs = exact_jobs(root, project, report, limit, search_path=search_path)
    return {"kind": "advisory-source-descent", "eligible": eligible, "limit": limit,
            "rows": evaluate_jobs(root, search_path, jobs, session=session), "acceptanceEvidence": False}


def combined_previews(root, project, report, limit, *, helper_limit=0, search_path=None, score_only=False):
    """Rank both replacement kinds using the same measured source scores."""
    if (limit or helper_limit) and search_path is None:
        search_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                              cwd=root, text=True).strip()
    jobs = []
    eligible = 0
    if limit:
        count, exact = exact_jobs(root, project, report, limit, search_path=search_path, score_only=score_only)
        jobs.extend(exact)
        eligible += count
    if helper_limit:
        from .helper_descent import helper_jobs
        count, helpers, placements = helper_jobs(root, project, report, helper_limit,
                                                   search_path=search_path, score_only=score_only)
        jobs.extend(helpers)
        eligible += count
    result = {"kind": "advisory-source-descent", "eligible": eligible, "limit": limit,
              "rows": evaluate_jobs(root, search_path, jobs) if jobs else [], "acceptanceEvidence": False}
    if score_only:
        result["scoreOnly"] = True
    if helper_limit:
        result["helperLimit"] = helper_limit
        result["crossModulePlacements"] = placements
    return result


def add_arguments(parser):
    parser.add_argument("--preview-exact", type=int, metavar="LIMIT",
                        help="preview up to LIMIT checked exact aliases")
    parser.add_argument("--preview-helpers", type=int, metavar="LIMIT",
                        help="preview up to LIMIT same-module generalized helpers")
    parser.add_argument("--qualify-descent", "--qualify-exact", dest="qualify_descent", action="store_true",
                        help="incrementally qualify the best improving preview in a detached worktree")
    parser.add_argument("--descent-steps", type=int, default=1, metavar="N",
                        help="maximum qualified replacements per transaction")
    parser.add_argument("--adopt-branch", metavar="NAME",
                        help="create a new local branch only after successful qualification")


def check_arguments(parser, args):
    if args.preview_exact is not None and (not args.propose or args.preview_exact <= 0):
        parser.error("--preview-exact requires --propose and a positive limit")
    if args.preview_helpers is not None and (not args.propose or args.preview_helpers <= 0):
        parser.error("--preview-helpers requires --propose and a positive limit")
    if args.qualify_descent and args.preview_exact is None and args.preview_helpers is None:
        parser.error("--qualify-descent requires at least one preview budget")
    if args.descent_steps <= 0 or (args.descent_steps != 1 and not args.qualify_descent):
        parser.error("--descent-steps requires a positive count and --qualify-descent for multiple steps")
    if args.adopt_branch is not None and not args.qualify_descent:
        parser.error("--adopt-branch requires --qualify-descent")


def attach_report(root, project, report, args, manifest, *, evidence_from, gir=False):
    if args.preview_exact is not None or args.preview_helpers is not None:
        report["sourceDescent"] = combined_previews(
            root, project, report, args.preview_exact or 0, helper_limit=args.preview_helpers or 0,
            score_only=args.qualify_descent)
    manifest.validate_current()
    if args.qualify_descent:
        from .descent_transaction import qualify_best
        report["sourceDescent"]["qualification"] = qualify_best(
            root, report["sourceDescent"], evidence_from=evidence_from,
            gir=gir, adopt_branch=args.adopt_branch,
            steps=args.descent_steps, scope=report["modules"])
    manifest.validate_current()
