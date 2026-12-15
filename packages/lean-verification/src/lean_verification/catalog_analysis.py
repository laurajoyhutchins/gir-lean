"""Read-only structural observations of stored Lean expression DAGs."""
import json
from .declaration_store import closure_many, validate_binding, compiler_references

# Each node is a tagged array. Only these positions are expression edges;
# universe levels and names are payloads, not expression nodes.
NODES = {
    "bvar": (2, ()), "fvar": (2, ()), "mvar": (2, ()), "sort": (2, ()),
    "const": (3, ()), "nat": (2, ()), "string": (2, ()),
    "app": (3, (1, 2)), "lam": (4, (2, 3)), "forall": (4, (2, 3)),
    "let": (5, (2, 3, 4)), "proj": (4, (3,)),
}


def measure_dag(dag):
    """Measure expression nodes, not parser tokens, levels or proof cost."""
    nodes = dag["nodes"]
    if not nodes or type(dag["root"]) is not int or dag["root"] != len(nodes) - 1:
        raise ValueError("Invalid expression root")
    expanded, depth, incoming = [], [], set()
    for i, node in enumerate(nodes):
        if not isinstance(node, list) or not node or not isinstance(node[0], str) or node[0] not in NODES:
            raise ValueError("Unknown expression node")
        arity, positions = NODES[node[0]]
        if len(node) != arity:
            raise ValueError("Invalid expression node arity")
        children = [node[p] for p in positions]
        if any(type(c) is not int or not 0 <= c < i for c in children):
            raise ValueError("Invalid expression edge")
        incoming.update(children)
        expanded.append(1 + sum(expanded[c] for c in children))
        depth.append(1 + max((depth[c] for c in children), default=0))
    # In a topologically ordered DAG with the root last, every other node
    # must have an incoming edge to be reachable from the root.
    if len(incoming) != len(nodes) - 1:
        raise ValueError("Unreachable expression node")
    return {"dag_nodes": len(nodes), "tree_nodes": expanded[-1], "depth": depth[-1]}


def snapshot(db, key):
    row = db.execute("SELECT source_key,tool_key FROM snapshot WHERE id=?", (key,)).fetchone()
    if row is None:
        raise ValueError("Unknown declaration snapshot: " + key)
    modules = [r[0] for r in db.execute("SELECT name FROM module WHERE snapshot=? ORDER BY name", (key,))]
    binding = None
    if db.execute("PRAGMA user_version").fetchone()[0] >= 3:
        record = db.execute("SELECT binding FROM snapshot_binding WHERE snapshot=?", (key,)).fetchone()
        if record is not None:
            binding = json.loads(record[0])
            validate_binding(modules, binding)
    return {"id": key, "source_key": row[0], "tool_key": row[1], "modules": modules,
            "replay_binding": binding}


def declarations(db, key):
    rows = {name: {"module": module, "kind": kind, "private": private,
                   "type": typ, "type_expression": t, "value_expression": v}
            for name, module, kind, private, typ, t, v in db.execute("""
                SELECT d.name,d.module,d.kind,d.private,d.type,t.expression,v.expression
                FROM local_declaration d
                LEFT JOIN declaration_expression t ON t.snapshot=d.snapshot AND t.name=d.name AND t.role='type'
                LEFT JOIN declaration_expression v ON v.snapshot=d.snapshot AND v.name=d.name AND v.role='value'
                WHERE d.snapshot=? ORDER BY d.name""", (key,))}
    for row in rows.values():
        row["kernel_metadata"] = None
        row["compiler_metadata"] = None
    if db.execute("PRAGMA user_version").fetchone()[0] >= 4:
        for name, payload in db.execute("SELECT name,payload FROM declaration_metadata WHERE snapshot=?", (key,)):
            fields = json.loads(payload)
            compiler = fields.pop("compiler", None)
            compiler_references(compiler)
            rows[name]["compiler_metadata"] = compiler
            rows[name]["kernel_metadata"] = {"fields": fields, "rule_expressions": []}
        for name, i, expression in db.execute("""SELECT name,rule_index,expression
                FROM recursor_rule_expression WHERE snapshot=? ORDER BY name,rule_index""", (key,)):
            rules = rows[name]["kernel_metadata"]["rule_expressions"]
            if i != len(rules):
                raise ValueError("Incomplete recursor rule order")
            rules.append(expression)
        for row in rows.values():
            m = row["kernel_metadata"]
            if m is not None and len(m["fields"].get("rules", [])) != len(m["rule_expressions"]):
                raise ValueError("Incomplete recursor rule observation")
    return rows


def profile(db, key):
    """Measure each distinct stored expression only once per report."""
    meta = snapshot(db, key)
    rows = declarations(db, key)
    selection = "SELECT expression FROM declaration_expression WHERE snapshot=?"
    params = (key,)
    if db.execute("PRAGMA user_version").fetchone()[0] >= 4:
        selection += " UNION SELECT expression FROM recursor_rule_expression WHERE snapshot=?"
        params += (key,)
    metrics = {identity: measure_dag(json.loads(dag)) for identity, dag in db.execute(
        "SELECT e.id,e.dag FROM expression e WHERE e.id IN (" + selection + ") ORDER BY e.id", params)}
    return {"snapshot": meta, "advisory": True, "metric": "normalized-expression-nodes",
            "declarations": rows, "expressions": metrics,
            "missing_compiler_metadata": [n for n, r in rows.items() if r["compiler_metadata"] is None],
            "missing_kernel_metadata": [n for n, r in rows.items() if r["kernel_metadata"] is None],
            "missing_types": [n for n, r in rows.items() if r["type_expression"] is None],
            "missing_values": [n for n, r in rows.items() if r["value_expression"] is None]}


def references(db, key):
    result = {}
    for source, target in db.execute("SELECT source,target FROM reference WHERE snapshot=?", (key,)):
        result.setdefault(source, set()).add(target)
    return result


def compare(db, old, new):
    """Compare observed declarations by name, never authorize receipt reuse."""
    before, after = snapshot(db, old), snapshot(db, new)
    if before["modules"] != after["modules"]:
        raise ValueError("Cannot compare different declaration scopes")
    a, b = declarations(db, old), declarations(db, new)
    ra, rb = references(db, old), references(db, new)
    added, removed = sorted(b.keys() - a.keys()), sorted(a.keys() - b.keys())
    changed, incomplete, presentation_only = {}, [], []
    for name in sorted(a.keys() & b.keys()):
        x, y = a[name], b[name]
        fields = [f for f in ("module", "kind", "private") if x[f] != y[f]]
        for field in ("type_expression", "value_expression", "kernel_metadata", "compiler_metadata"):
            if x[field] != y[field]:
                fields.append(field if x[field] is not None and y[field] is not None else field + "_coverage")
        if ra.get(name, set()) != rb.get(name, set()):
            fields.append("references")
        partial = any(r[f] is None for r in (x, y) for f in ("type_expression", "value_expression"))
        if partial:
            incomplete.append(name)
        if x["type"] != y["type"]:
            if not fields and not partial:
                presentation_only.append(name)
            else:
                fields.append("display_type")
        if fields:
            changed[name] = fields
    seeds = set(added) | set(removed) | set(changed)
    ia = _dependency_identities(before, a, ra, external_boundary(db, old))["declarations"]
    ib = _dependency_identities(after, b, rb, external_boundary(db, new))["declarations"]
    from .lowered_ir import compare_index
    return {"old": before, "new": after, "advisory": True,
            "lowered_ir_comparison": compare_index((before["replay_binding"] or {}).get("lowered_ir"),
                                                   (after["replay_binding"] or {}).get("lowered_ir")),
            "observed_dependency_identity_changes": [n for n in sorted(a.keys() & b.keys())
                if ia[n]["identity"] != ib[n]["identity"]],
            "tool_context_changed": before["tool_key"] != after["tool_key"],
            "added": added, "removed": removed, "changed": changed,
            "presentation_only": presentation_only,
            "incomplete_expression_observations": incomplete,
            "incomplete_compiler_metadata_observations": [n for n in sorted(a.keys() & b.keys())
                if a[n]["compiler_metadata"] is None or b[n]["compiler_metadata"] is None],
            "incomplete_kernel_metadata_observations": [n for n in sorted(a.keys() & b.keys())
                if a[n]["kernel_metadata"] is None or b[n]["kernel_metadata"] is None],
            "affected_old": sorted(set(closure_many(db, old, seeds, reverse=True)) & a.keys()),
            "affected_new": sorted(set(closure_many(db, new, seeds, reverse=True)) & b.keys()),
            "external_dependencies_unexpanded": True, "qualification_evidence": False}


def indexed_selection(db, key, modules, *, source_key, tool_key):
    """Select repeated strict type identities, not all possible shape matches.

    The index is advisory. Require a complete type observation for every
    eligible declaration and the same captured inputs before using it.
    """
    meta = snapshot(db, key)
    if (meta["modules"] != sorted(set(modules)) or meta["source_key"] != source_key
            or meta["tool_key"] != tool_key):
        raise ValueError("Catalog snapshot scope or captured inputs differ; refresh the catalog")
    eligible = db.execute("""
        SELECT count(*) FROM local_declaration
        WHERE snapshot=? AND kind IN ('definition','theorem')""", (key,)).fetchone()[0]
    observed = db.execute("""
        SELECT count(*) FROM declaration_expression t
        JOIN local_declaration d ON d.snapshot=t.snapshot AND d.name=t.name
        WHERE t.snapshot=? AND t.role='type' AND d.kind IN ('definition','theorem')""",
        (key,)).fetchone()[0]
    if observed != eligible:
        raise ValueError("Incomplete eligible type observations; refresh the catalog")
    # Group by indexed expression identity, not by displayed statement or
    # reconstructed Lean terms. Include both kinds as a safe broad filter.
    rows = db.execute("""
        WITH eligible(name, expression) AS (
            SELECT d.name,t.expression FROM local_declaration d
            JOIN declaration_expression t ON t.snapshot=d.snapshot AND t.name=d.name AND t.role='type'
            WHERE d.snapshot=? AND d.kind IN ('definition','theorem')
        ), repeated(expression) AS (
            SELECT expression FROM eligible GROUP BY expression HAVING count(*)>1
        )
        SELECT e.name,count(r.source) FROM eligible e
        JOIN repeated p ON p.expression=e.expression
        LEFT JOIN reference r ON r.snapshot=? AND r.target=e.name AND r.source<>e.name
        GROUP BY e.name ORDER BY e.name""", (key, key))
    return {"snapshot": key, "eligible": eligible, "members": dict(rows)}


def external_boundary(db, key):
    return {n for (n,) in db.execute(
        "SELECT name FROM external_boundary WHERE snapshot=?", (key,))}


def dependency_identities(db, key):
    """Read the dependency-sensitive identities of a stored observation."""
    return _dependency_identities(snapshot(db, key), declarations(db, key),
                                  references(db, key), external_boundary(db, key))


def _dependency_identities(meta, rows, edges, boundary):
    """Hash the observed dependency graph, not the complete Lean environment.

    Missing expression data and external stubs taint all transitive users.
    Tool context is included; source context is deliberately not global, so
    independent source edits can preserve observed declaration identities.
    """
    from hashlib import sha256
    from .declaration_store import encode
    from .graph import dependency_components

    def digest(payload):
        return sha256(encode(payload).encode()).hexdigest()

    nodes = rows.keys() | boundary
    if set(edges) - nodes:
        raise ValueError("Unknown dependency source")
    graph = {n: edges.get(n, set()) | compiler_references(rows[n]["compiler_metadata"])
             if n in rows else edges.get(n, set()) for n in nodes}
    if any(graph[n] for n in boundary):
        raise ValueError("Unexpected outgoing edges for external boundary")
    identities = {}
    binding = meta["replay_binding"]
    external_context = (None if binding is None else
                        digest([binding["external_preparation"], binding["external_root_keys"]]))
    for members in dependency_components(graph):
        member_set = set(members)
        payload = []
        flags = set()
        for n in members:
            if n in boundary:
                local = ["external-boundary", n]
                if external_context is not None:
                    local.append(external_context)
                    flags.add("external_module_context_only")
                else:
                    flags.add("unobserved_external")
            else:
                row = rows[n]
                t, v = row["type_expression"], row["value_expression"]
                local = ["declaration", n, row["module"], row["kind"], row["private"], t, v,
                         row["type"] if t is None else None]
                if t is None:
                    flags.add("missing_type")
                if v is None and row["kind"] in {"definition", "theorem", "opaque"}:
                    flags.add("missing_value")
                if row["kernel_metadata"] is None:
                    flags.add("missing_kernel_metadata")
                    if row["kind"] in {"inductive", "constructor", "recursor", "quotient"}:
                        flags.add("unobserved_generated_metadata")
                else:
                    local.append(row["kernel_metadata"])
                compiler = row["compiler_metadata"]
                if compiler is None:
                    flags.add("missing_compiler_metadata")
                else:
                    local.append(compiler)
                    if compiler["extern"] is not None:
                        flags.add("unbound_foreign_code")
            deps = []
            for d in sorted(graph[n]):
                if d in member_set:
                    deps.append([d, "internal"])
                else:
                    dep = identities[d]
                    deps.append([d, dep["identity"]])
                    flags.update(dep["coverage_gaps"])
            payload.append([local, deps])
        component = digest(["observed-declaration-component", 1, meta["tool_key"], payload])
        gaps = sorted(flags)
        for n in members:
            identities[n] = {"identity": digest(["observed-declaration", 1, component, n]),
                             "component": component, "coverage_gaps": gaps}
    return {"snapshot": meta, "advisory": True, "qualification_evidence": False,
            "identity_scope": "observed-logical-and-compiler-declaration-graph",
            "unobserved_metadata": ["unobserved_environment_extensions", "compiled_ir_and_native_semantics",
                                    "independent_source_object_correspondence"],
            "component_count": len({r["component"] for r in identities.values()}),
            "declarations": {n: identities[n] for n in sorted(rows)},
            "external_boundary": {n: identities[n] for n in sorted(boundary)}}
