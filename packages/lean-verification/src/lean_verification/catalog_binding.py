"""Capture a catalog inside the existing isolated qualification transaction."""
from dataclasses import dataclass
from pathlib import PurePosixPath, Path
import time
from .declaration_store import validate_binding, validate_catalog, ingest
from .replay_cache import digest


@dataclass
class CatalogCapture:
    rows: list | None
    binding: dict
    snapshot_key: str | None
    metrics: dict

    def publish(self, path, modules, *, source_key, tool_key):
        start = time.monotonic()
        path = Path(path)
        before = path.stat().st_size if path.exists() else 0
        if self.snapshot_key is None:
            path.parent.mkdir(parents=True, exist_ok=True)
            self.snapshot_key = ingest(path, modules, self.rows, source_key=source_key,
                                       tool_key=tool_key, binding=self.binding)
        else:
            from .catalog_reuse import check_published
            check_published(path, self.snapshot_key, source_key, tool_key, self.binding)
        self.metrics.update(publication_seconds=round(time.monotonic() - start, 6),
                            database_bytes=path.stat().st_size,
                            database_growth_bytes=path.stat().st_size - before)
        return self.snapshot_key


def observe_replay_catalog(root, out, modules, env, *, obligations, trace,
                           preparation, prepared, external_key, external_nodes,
                           compilation_key, reuse_at=None, source_key=None, tool_key=None):
    """Return observations and references to existing checked transaction keys.

    No receipt is issued by this function. The caller publishes the database
    only after the ordinary qualification transaction has succeeded.
    """
    from .compiled import inventory
    from .inspection import collect

    names = sorted(modules)
    if set(obligations.objects) != set(names) or set(obligations.keys) != set(names):
        raise ValueError("Incomplete qualified object coverage for catalog")
    axiom_key = obligations.result_keys["transitive-axioms"]
    if trace.checked is None:
        raise ValueError("Catalog requires a checked qualification trace")
    checked = {r["key"]: (r["kind"], r["name"]) for r in trace.checked}
    expected = {k: ("module", n) for n, k in obligations.keys.items()}
    expected.update({k: ("external-root", n) for n, k in external_nodes.items()})
    expected[prepared] = ("preparation", "external-preparation")
    expected[axiom_key] = ("obligation", "transitive-axioms")
    if compilation_key is not None:
        expected[compilation_key] = ("obligation", "lake-compilation")
    if any(checked.get(k) != subject for k, subject in expected.items()):
        raise ValueError("Catalog prerequisites absent from checked trace")
    if external_nodes != {n: digest(["external-root", n, k]) for n, k in external_key.items()}:
        raise ValueError("External root identity coverage mismatch")
    objects = {
        (PurePosixPath(n.replace(".", "/")).parent / file).as_posix(): sha
        for n in names for file, sha in obligations.objects[n].items()
    }
    preparation.validate_current()
    if inventory(out, names) != objects:
        raise RuntimeError("Qualified local objects changed before catalog inspection")
    context = {
        "method": "source-replay" if compilation_key is None else "lake-compilation",
        "module_keys": dict(obligations.keys),
        "module_object_keys": {n: digest(obligations.objects[n]) for n in names},
        "local_objects_sha256": digest(objects),
        "external_preparation": prepared,
        "external_root_keys": dict(external_key),
        "external_identity_mode": preparation.result["identity_mode"],
        "axiom_obligation": axiom_key,
        "compilation_key": compilation_key,
    }
    metrics = {"modules": len(names), "lookup_seconds": 0.0, "inspection_seconds": 0.0,
               "validation_seconds": 0.0, "ir_index_seconds": 0.0}
    snapshot_key, binding, reused, expressions = None, None, {}, {}
    if reuse_at is not None:
        from .catalog_reuse import lookup
        if source_key is None or tool_key is None:
            raise ValueError("Catalog reuse requires source and tool identities")
        start = time.monotonic()
        snapshot_key, binding, reused, expressions = lookup(reuse_at, source=source_key, tool=tool_key,
                                               context=context, objects=objects)
        metrics["lookup_seconds"] = round(time.monotonic() - start, 6)
    if snapshot_key is not None:
        rows = None
        metrics.update(mode="snapshot-reuse", declarations_observed=0,
                       expression_declarations_observed=0, expression_declarations_reused=0,
                       expression_modules_reused=0,
                       ir_modules_observed=0, ir_modules_reused=len(names))
    else:
        start = time.monotonic()
        options = {"ir_modules": sorted(set(names) - reused.keys())} if reused else {}
        if expressions:
            options["expression_modules"] = sorted(expressions)
        records = collect(root, names, "catalog", env=env, identities=True, lowered_ir=True,
                          observe_origins=True, **options)
        metrics["inspection_seconds"] = round(time.monotonic() - start, 6)
        start = time.monotonic()
        from .catalog_reuse import restore_expressions
        rows, intrinsic, reused_count, reused_modules = restore_expressions(records, names, expressions)
        rows = validate_catalog(names, rows)
        ir_records = [r for r in records if r.get("recordKind") in {"ir-module", "ir-symbol"}]
        if any(r.get("recordKind") not in {None, "ir-module", "ir-symbol", "expression-scope"} for r in records):
            raise ValueError("Unexpected catalog observation record")
        if any("typeExpr" not in r for r in rows):
            raise ValueError("Catalog inspection did not observe all expression types")
        if any("kernelMetadata" not in r for r in rows):
            raise ValueError("Catalog inspection did not observe all kernel metadata")
        if any("compilerMetadata" not in r for r in rows):
            raise ValueError("Catalog inspection did not observe selected compiler metadata")
        metrics["validation_seconds"] = round(time.monotonic() - start, 6)
        start = time.monotonic()
        from .lowered_ir import collect_index
        ir_index = collect_index(names, rows, ir_records, objects, reused=reused)
        binding = dict(context, lowered_ir=ir_index, expression_modules=intrinsic)
        validate_binding(names, binding)
        metrics["ir_index_seconds"] = round(time.monotonic() - start, 6)
        metrics.update(mode="partial-expression-reuse" if reused_modules else
                            ("partial-ir-reuse" if reused else "fresh"), declarations_observed=len(rows),
                       expression_declarations_observed=len(rows) - reused_count,
                       expression_declarations_reused=reused_count, expression_modules_reused=reused_modules,
                       ir_modules_observed=len(names) - len(reused), ir_modules_reused=len(reused))
    if inventory(out, names) != objects:
        raise RuntimeError("Qualified local objects changed during catalog inspection")
    preparation.validate_current()
    metrics["ir_symbols"] = sum(len(m["symbols"]) for m in binding["lowered_ir"]["modules"].values())
    return CatalogCapture(rows, binding, snapshot_key, metrics)
