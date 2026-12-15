"""Capture a catalog inside the existing isolated qualification transaction."""
from pathlib import PurePosixPath
from .declaration_store import validate_binding, validate_catalog
from .replay_cache import digest


def observe_replay_catalog(root, out, modules, env, *, obligations, trace,
                           preparation, prepared, external_key, external_nodes,
                           compilation_key):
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
    records = collect(root, names, "catalog", env=env, identities=True, lowered_ir=True)
    rows = validate_catalog(names, [r for r in records if "recordKind" not in r])
    ir_records = [r for r in records if "recordKind" in r]
    if any("typeExpr" not in r for r in rows):
        raise ValueError("Catalog inspection did not observe all expression types")
    if any("kernelMetadata" not in r for r in rows):
        raise ValueError("Catalog inspection did not observe all kernel metadata")
    if any("compilerMetadata" not in r for r in rows):
        raise ValueError("Catalog inspection did not observe selected compiler metadata")
    if inventory(out, names) != objects:
        raise RuntimeError("Qualified local objects changed during catalog inspection")
    preparation.validate_current()
    from .lowered_ir import collect_index
    ir_index = collect_index(names, rows, ir_records, objects)
    binding = {
        "method": "source-replay" if compilation_key is None else "lake-compilation",
        "module_keys": dict(obligations.keys),
        "local_objects_sha256": digest(objects),
        "external_preparation": prepared,
        "external_root_keys": dict(external_key),
        "external_identity_mode": preparation.result["identity_mode"],
        "axiom_obligation": axiom_key,
        "compilation_key": compilation_key,
        "lowered_ir": ir_index,
    }
    validate_binding(names, binding)
    return rows, binding
