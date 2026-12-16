"""Reuse observations, never qualification evidence, from an append-only catalog."""
from contextlib import closing
from itertools import groupby
import json
from pathlib import Path
import sqlite3

from .declaration_store import snapshot_digest, validate_binding


def bound_rows(db, key):
    """Reconstruct canonical bound observations one declaration at a time."""
    refs = iter(groupby(db.execute("SELECT source,target FROM reference WHERE snapshot=? "
                                  "ORDER BY source,target", (key,)), key=lambda row: row[0]))
    rules = iter(groupby(db.execute("""SELECT r.name,r.rule_index,e.dag
        FROM recursor_rule_expression r LEFT JOIN expression e ON e.id=r.expression
        WHERE r.snapshot=? ORDER BY r.name,r.rule_index""", (key,)), key=lambda row: row[0]))
    ref_group, rule_group = next(refs, None), next(rules, None)
    for name, module, kind, typ, private, t, v, metadata in db.execute("""
        SELECT d.name,d.module,d.kind,d.type,d.private,te.dag,ve.dag,m.payload
        FROM local_declaration d
        LEFT JOIN declaration_expression t ON t.snapshot=d.snapshot AND t.name=d.name AND t.role='type'
        LEFT JOIN declaration_expression v ON v.snapshot=d.snapshot AND v.name=d.name AND v.role='value'
        LEFT JOIN expression te ON te.id=t.expression
        LEFT JOIN expression ve ON ve.id=v.expression
        LEFT JOIN declaration_metadata m ON m.snapshot=d.snapshot AND m.name=d.name
        WHERE d.snapshot=? ORDER BY d.name""", (key,)):
        if t is None or metadata is None:
            raise ValueError("Incomplete bound catalog observation")
        fields = json.loads(metadata)
        compiler = fields.pop("compiler", None)
        if compiler is None:
            raise ValueError("Incomplete bound compiler observation")
        references, rule_exprs = [], []
        if ref_group is not None and ref_group[0] == name:
            references = [r[1] for r in ref_group[1]]
            ref_group = next(refs, None)
        if rule_group is not None and rule_group[0] == name:
            for _, index, dag in rule_group[1]:
                if index != len(rule_exprs) or dag is None:
                    raise ValueError("Incomplete bound recursor observation")
                rule_exprs.append(json.loads(dag))
            rule_group = next(rules, None)
        if len(rule_exprs) != len(fields.get("rules", [])):
            raise ValueError("Incomplete bound recursor observation")
        yield dict(name=name, module=module, kind=kind, type=typ, privateName=bool(private),
                   references=references, typeExpr=json.loads(t), valueExpr=None if v is None else json.loads(v),
                   kernelMetadata=fields, compilerMetadata=compiler, ruleExprs=rule_exprs)
    if ref_group is not None or rule_group is not None:
        raise ValueError("Unexpected catalog reference or recursor owner")


def verify_snapshot(db, key, source, tool, modules, binding, *, retain=()):
    """Hash the historical rows once; retain only selected intrinsic observations."""
    retained = {module: {} for module in retain}
    def rows():
        for row in bound_rows(db, key):
            if row["module"] in retained:
                retained[row["module"]][row["name"]] = row
            yield row
    if snapshot_digest(source, tool, modules, rows(), binding) != key:
        raise ValueError("Stored catalog observation identity mismatch: " + key)
    return retained


def matching_ir(binding, context, objects, missing):
    """IR payload and named calls are intrinsic to the pinned stored IR."""
    return {m: record for m, record in binding["lowered_ir"]["modules"].items()
            if m in missing and binding["module_keys"][m] == context["module_keys"][m]
            and all(objects.get(p) == h for p, h in record["artifacts"].items())}


def matching_expressions(binding, context, missing):
    """Require the checked receipt and all module artifact bytes, plus origin coverage."""
    return {m for m in binding.get("expression_modules", []) if m in missing
            and binding["module_keys"][m] == context["module_keys"][m]
            and binding["module_object_keys"][m] == context["module_object_keys"][m]}


def restore_expressions(records, modules, cached):
    """Reassemble canonical rows, retaining fresh contextual metadata and type display."""
    scopes = [r for r in records if r.get("recordKind") == "expression-scope"]
    if len(scopes) != 1 or set(scopes[0]) != {"recordKind", "intrinsicModules", "reusedModules"}:
        raise ValueError("Missing expression origin observation")
    def module_set(field):
        values = scopes[0][field]
        if (not isinstance(values, list) or any(not isinstance(m, str) or m not in modules for m in values)
                or len(set(values)) != len(values)):
            raise ValueError("Invalid expression origin scope")
        return set(values)
    intrinsic, reused = module_set("intrinsicModules"), module_set("reusedModules")
    if reused != intrinsic.intersection(cached):
        raise ValueError("Invalid reused expression scope")
    rows, seen = [], {m: set() for m in reused}
    fields = {"references", "typeExpr", "valueExpr", "ruleExprs"}
    for row in records:
        if "recordKind" in row:
            continue
        module, name = row["module"], row["name"]
        if module in reused:
            old = cached[module].get(name)
            if (old is None or fields.intersection(row) or type(row.get("hasValue")) is not bool
                    or row["hasValue"] != (old["valueExpr"] is not None)
                    or any(row[k] != old[k] for k in ("kind", "privateName"))
                    or any(row["kernelMetadata"][k] != old["kernelMetadata"][k]
                           for k in ("name", "universeArity"))):
                raise ValueError("Reused declaration origin mismatch: " + name)
            row = {k: v for k, v in row.items() if k != "hasValue"}
            row.update({k: old[k] for k in fields})
            seen[module].add(name)
        elif "hasValue" in row:
            raise ValueError("Unexpected partial declaration observation")
        rows.append(row)
    if any(seen[m] != cached[m].keys() for m in reused):
        raise ValueError("Incomplete reused declaration coverage")
    return rows, sorted(intrinsic), sum(map(len, seen.values())), len(reused)


def lookup(path, *, source, tool, context, objects):
    """Select a complete previous snapshot, or reusable module IR indexes.

    Require identical inspector/tool identity, module receipt keys and actual
    IR artifact hashes. Validate the historical canonical observation before
    trusting its index. Compiler attributes, kernel reducibility and type
    display are environment-dependent and must be freshly observed on edits.
    """
    path = Path(path)
    if not path.exists():
        return None, None, {}, {}
    with closing(sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True)) as db:
        db.execute("BEGIN")
        if db.execute("PRAGMA user_version").fetchone()[0] != 4:
            return None, None, {}, {}
        query = """SELECT s.id,s.source_key,b.binding
            FROM snapshot s JOIN snapshot_binding b ON b.snapshot=s.id
            WHERE s.tool_key=?"""
        scope = set(context["module_keys"])
        def candidate(key, raw):
            binding = json.loads(raw)
            if "lowered_ir" not in binding:
                return None, None
            modules = [row[0] for row in db.execute("SELECT name FROM module WHERE snapshot=? ORDER BY name", (key,))]
            validate_binding(modules, binding)
            return modules, binding

        # Exact hits take priority over newer snapshots of a different transaction.
        for key, _, raw in db.execute(query + " AND s.source_key=? ORDER BY s.rowid DESC", (tool, source)):
            modules, binding = candidate(key, raw)
            if (binding is not None and {k: v for k, v in binding.items() if k not in {"lowered_ir", "expression_modules"}} == context
                    and set(matching_ir(binding, context, objects, scope)) == scope):
                verify_snapshot(db, key, source, tool, modules, binding)
                return key, binding, {}, {}
        missing, reused, expressions = set(scope), {}, {}
        missing_expressions = set(scope)
        for key, previous_source, raw in db.execute(query + " ORDER BY s.rowid DESC", (tool,)):
            modules, binding = candidate(key, raw)
            if binding is None:
                continue
            available = matching_ir(binding, context, objects, missing)
            reusable = matching_expressions(binding, context, missing_expressions)
            if not available and not reusable:
                continue
            expressions.update(verify_snapshot(db, key, previous_source, tool, modules, binding,
                                               retain=reusable))
            reused.update(available)
            missing.difference_update(available)
            missing_expressions.difference_update(reusable)
            if not missing and not missing_expressions:
                break
        return None, None, reused, expressions


def check_published(path, key, source, tool, binding):
    """Do not return a reused key from a removed or replaced catalog."""
    with closing(sqlite3.connect(Path(path).resolve().as_uri() + "?mode=ro", uri=True)) as db:
        found = db.execute("""SELECT s.source_key,s.tool_key,b.binding
            FROM snapshot s JOIN snapshot_binding b ON b.snapshot=s.id
            WHERE s.id=?""", (key,)).fetchone()
        if found is None or found[:2] != (source, tool) or json.loads(found[2]) != binding:
            raise ValueError("Reused catalog snapshot changed before publication")
