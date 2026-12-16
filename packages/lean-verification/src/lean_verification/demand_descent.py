"""Turn checked demand observations into ordinary hash-bound source previews."""
import json
from pathlib import Path
import subprocess

from .descent import _body_job, compile_variant
from .baseline_pool import compile_baseline
from .helper_descent import compare_rewrite
from .inspection import NAME
from .scoring_session import evaluate_jobs


def _rewrite_job(root, module, source, target, value, *, search_path, score_only, benchmark=None):
    def check(root, env, scratch, module, source, edited, replies):
        before, after = scratch / "before", scratch / "after"
        compile_baseline(replies, compile_variant, root, env, before, module, source)
        compile_variant(root, env, after, module, edited)
        return {"comparison": compare_rewrite(root, env, before, after, module.name, target)}
    return _body_job(root, module, source, "rewrite", {"target": target},
                     lambda path: ("--rewrite-preview", path, target, value), check,
                     search_path=search_path, score_only=score_only, benchmark=benchmark)


def demand_previews(root, project, report, limit, *, search_path=None, score_only=False, benchmark=None):
    """Reuse grouped scoring, baseline compilation and the existing descent gate.

    The report is advisory: even a reported kernel proof is not a proof of the
    re-elaborated source. Unsupported private names and non-definitional
    observation equalities must not be silently accepted.
    """
    root = Path(root).resolve()
    if (type(limit) is not int or limit <= 0 or report.get("kind") != "demand-report"
            or report.get("advisory") is not True or not isinstance(report.get("candidates"), list)
            or report.get("candidateDeclarations") != len(report["candidates"])):
        raise ValueError("invalid demand report or preview limit")
    modules = project.qualification_modules()
    if benchmark is not None:
        from .runtime_benchmark import validate_spec
        if not score_only or validate_spec(benchmark)["module"] not in modules:
            raise ValueError("runtime descent requires qualification of the benchmark module")
    targets = report.get("targets")
    if not isinstance(targets, list) or not set(targets) <= modules.keys():
        raise ValueError("demand targets outside qualification scope")
    entries = set()
    for row in report["candidates"]:
        module, target = row["module"], row["name"]
        if module not in targets:
            raise ValueError("demand candidate outside target scope")
        if benchmark is not None and module != benchmark["module"]:
            continue
        if not NAME.fullmatch(target):
            continue
        for field in ("proposal", "observationProposal"):
            proposal = row.get(field)
            if not isinstance(proposal, dict) or proposal.get("status") != "kernel-checked":
                continue
            value = proposal.get("value")
            if isinstance(value, str) and value and len(value.encode("utf-8")) <= 65536:
                entries.add((module, target, value))
    if search_path is None and entries:
        search_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                              cwd=root, text=True).strip()
    jobs = [_rewrite_job(root, modules[name], project.read_source(modules[name].path).encode("utf-8"),
                         target, value, search_path=search_path, score_only=score_only, benchmark=benchmark)
            for name, target, value in sorted(entries)[:limit]]
    return {"kind": "advisory-source-descent", "eligible": len(entries), "limit": limit,
            "rows": evaluate_jobs(root, search_path, jobs) if jobs else [],
            "scoreOnly": score_only, "acceptanceEvidence": False}


def run_cli(root, argv, *, adapter, gir=False):
    import argparse
    from .input_manifest import InputManifest
    from .descent_transaction import qualify_best
    parser = argparse.ArgumentParser(prog="demand-descent")
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--limit", type=int, default=8)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--qualify-descent", action="store_true")
    parser.add_argument("--adopt-branch")
    parser.add_argument("--benchmark", type=Path,
                        help="tracked Lean workload importing only the rewritten module; require measured runtime improvement")
    args = parser.parse_args(argv)
    if args.limit <= 0 or (args.adopt_branch and not args.qualify_descent):
        parser.error("positive limit required; adoption requires qualification")
    if args.benchmark is not None and not args.qualify_descent:
        parser.error("--benchmark requires --qualify-descent")
    root = Path(root).resolve()
    manifest = InputManifest.capture(root)
    benchmark = None
    if args.benchmark is not None:
        from .runtime_benchmark import make_spec
        benchmark = make_spec(root, manifest, args.benchmark)
    report = json.loads(args.report.read_text(encoding="utf-8"))
    result = demand_previews(root, adapter.project(manifest), report, args.limit,
                             score_only=args.qualify_descent, benchmark=benchmark)
    manifest.validate_current()
    if args.qualify_descent:
        result["qualification"] = qualify_best(root, result, evidence_from=adapter.cache,
                                                gir=gir, adopt_branch=args.adopt_branch)
    manifest.validate_current()
    output = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.write_text(output, encoding="utf-8")
    else:
        print(output, end="")
