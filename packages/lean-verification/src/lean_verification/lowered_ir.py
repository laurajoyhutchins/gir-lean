"""Index native stored IR without retaining a second executable representation."""
import re

from .declaration_store import encode, natural, structural_name
from .replay_cache import digest


def name_key(record):
    if (not isinstance(record, dict) or set(record) != {"name", "display"}
            or not structural_name(record["name"]) or not isinstance(record["display"], str)
            or not record["display"]):
        raise ValueError("Malformed lowered IR symbol name")
    return encode(record["name"])


def artifact_paths(module, mode):
    stem = module.replace(".", "/")
    return {stem + ext for ext in ({".ir", ".ir.sig"} if mode == "module-ir" else {".olean"})}


def validate_index(modules, index):
    if not isinstance(index, dict) or set(index) != {"encoding", "modules"} or index["encoding"] != 1:
        raise ValueError("Unsupported lowered IR observation encoding")
    records = index["modules"]
    if not isinstance(records, dict) or set(records) != set(modules):
        raise ValueError("Incomplete lowered IR module coverage")
    for module, record in records.items():
        if (not isinstance(record, dict) or set(record) != {"format", "artifacts", "symbols"}
                or record["format"] not in {"module-ir", "legacy-olean"}
                or not isinstance(record["artifacts"], dict)
                or set(record["artifacts"]) != artifact_paths(module, record["format"])
                or not isinstance(record["symbols"], list)):
            raise ValueError("Malformed lowered IR module observation")
        def checksum(value):
            return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None
        if not all(map(checksum, record["artifacts"].values())):
            raise ValueError("Malformed lowered IR artifact digest")
        seen = set()
        for symbol in record["symbols"]:
            if (not isinstance(symbol, dict) or set(symbol) != {"symbol", "kind", "sha256", "calls", "declaration"}
                    or symbol["kind"] not in {"function", "extern"} or not checksum(symbol["sha256"])
                    or not isinstance(symbol["calls"], list)
                    or (symbol["declaration"] is not None and not isinstance(symbol["declaration"], str))):
                raise ValueError("Malformed lowered IR symbol observation")
            key = name_key(symbol["symbol"])
            if key in seen:
                raise ValueError("Duplicate lowered IR symbol")
            seen.add(key)
            calls = [name_key(call) for call in symbol["calls"]]
            if len(calls) != len(set(calls)) or (symbol["kind"] == "extern" and calls):
                raise ValueError("Malformed lowered IR call targets")


def exact_links(rows):
    return {(r["module"], encode(r["kernelMetadata"]["name"])): r["name"]
            for r in rows if "kernelMetadata" in r}


def validate_links(rows, index):
    links = exact_links(rows)
    for module, record in index["modules"].items():
        for symbol in record["symbols"]:
            expected = links.get((module, name_key(symbol["symbol"])))
            if symbol["declaration"] != expected:
                raise ValueError("Lowered IR declaration link mismatch")


def collect_index(modules, rows, records, objects, *, reused=None):
    """Fingerprint each typed native observation; keep only the index and hashes.

    Artifact bytes stay in the ordinary qualification evidence bank. Exact
    names are linked only within the observed owning module. Generated symbols
    without a kernel declaration remain independently addressable.
    """
    index = {"encoding": 1, "modules": {}}
    links = exact_links(rows)
    reused = {} if reused is None else reused
    if not set(reused) <= set(modules):
        raise ValueError("Unexpected reused lowered IR module")
    validate_index(reused, {"encoding": 1, "modules": reused})
    for module, record in reused.items():
        if any(objects.get(p) != h for p, h in record["artifacts"].items()):
            raise ValueError("Reused lowered IR artifact mismatch")
        index["modules"][module] = dict(record, symbols=[
            dict(symbol, declaration=links.get((module, name_key(symbol["symbol"]))))
            for symbol in record["symbols"]])
    symbols = {m: [] for m in modules if m not in reused}
    for record in records:
        module = record.get("module")
        if module not in symbols:
            raise ValueError("Unexpected lowered IR module")
        if record.get("recordKind") == "ir-symbol":
            if set(record) != {"recordKind", "module", "observation"} or module in index["modules"]:
                raise ValueError("Malformed lowered IR observation stream")
            obs = record["observation"]
            if not isinstance(obs, dict) or set(obs) != {"symbol", "payload", "calls"}:
                raise ValueError("Malformed lowered IR observation")
            name = name_key(obs["symbol"])
            payload = obs["payload"]
            if (not isinstance(payload, list) or not payload or
                    not ((payload[0] == "function" and len(payload) == 7)
                         or (payload[0] == "extern" and len(payload) == 4))):
                raise ValueError("Malformed native IR payload")
            if not isinstance(obs["calls"], list):
                raise ValueError("Malformed lowered IR call targets")
            symbols[module].append({"symbol": obs["symbol"], "kind": payload[0],
                                    "sha256": digest(["native-ir", 1, obs["symbol"]["name"], payload]),
                                    "calls": sorted(obs["calls"], key=name_key),
                                    "declaration": links.get((module, name))})
        elif record.get("recordKind") == "ir-module":
            if (set(record) != {"recordKind", "module", "symbolCount", "isModule"}
                    or module in index["modules"] or not natural(record["symbolCount"])
                    or record["symbolCount"] != len(symbols[module]) or type(record["isModule"]) is not bool):
                raise ValueError("Incomplete lowered IR symbol stream")
            mode = "module-ir" if record["isModule"] else "legacy-olean"
            paths = artifact_paths(module, mode)
            if not paths <= objects.keys():
                raise ValueError("Missing stored lowered IR artifacts: " + module)
            index["modules"][module] = {"format": mode,
                "artifacts": {p: objects[p] for p in sorted(paths)},
                "symbols": sorted(symbols[module], key=lambda s: name_key(s["symbol"]))}
        else:
            raise ValueError("Unexpected lowered IR record")
    validate_index(modules, index)
    validate_links(rows, index)
    return index


def compare_index(before, after, *, before_context=None, after_context=None):
    """Direct symbol and transitive named-target changes, not executable equivalence."""
    if before is None or after is None:
        return {"available": False, "old_observed": before is not None, "new_observed": after is not None}
    validate_index(before["modules"], before)
    validate_index(after["modules"], after)
    a, _, ia = _identity_graph(before, before_context)
    b, _, ib = _identity_graph(after, after_context)
    changed = [k for k in sorted(a.keys() & b.keys()) if ia[k]["identity"] != ib[k]["identity"]]
    old_affected = set(changed) | (a.keys() - b.keys())
    new_affected = set(changed) | (b.keys() - a.keys())
    # An exact link can change even when the symbol payload does not.
    relinked = {k for k in a.keys() & b.keys() if a[k]["declaration"] != b[k]["declaration"]}
    def linked(keys, records):
        return sorted({records[k]["declaration"] for k in keys if records[k]["declaration"] is not None})
    def describe(key, records):
        return {"module": key[0], **records[key]}
    return {"available": True, "added": [describe(k, b) for k in sorted(b.keys() - a.keys())],
            "removed": [describe(k, a) for k in sorted(a.keys() - b.keys())],
            "changed": [{"old": describe(k, a), "new": describe(k, b)} for k in sorted(a.keys() & b.keys())
                        if a[k] != b[k]],
            "transitive_identity_changes": [{"module": k[0], "symbol": b[k]["symbol"],
                "declaration": b[k]["declaration"], "old_identity": ia[k]["identity"],
                "new_identity": ib[k]["identity"], "coverage_gaps": ib[k]["coverage_gaps"]}
                for k in changed],
            "affected_linked_declarations_old": linked(old_affected | relinked, a),
            "affected_linked_declarations_new": linked(new_affected | relinked, b),
            "changed_artifact_modules": [m for m in sorted(before["modules"].keys() & after["modules"].keys())
                if before["modules"][m]["artifacts"] != after["modules"][m]["artifacts"]],
            "qualification_evidence": False}


def snapshot_context(meta):
    """Use existing tool and external preparation identities, not source hashes."""
    binding = meta.get("replay_binding")
    return {"tool_key": meta["tool_key"],
            "external_context": None if binding is None else digest([
                binding["external_preparation"], binding["external_root_keys"]])}


def _symbols(index):
    return {(m, name_key(s["symbol"])): s for m, r in index["modules"].items()
            for s in r["symbols"]}


def _identity_graph(index, context):
    """Resolve names globally, with explicit stubs for absent/ambiguous providers."""
    from .graph import dependency_fingerprints

    if "" in index["modules"]:
        raise ValueError("Empty module name in lowered IR index")
    symbols = _symbols(index)
    providers = {}
    for key in sorted(symbols):
        providers.setdefault(key[1], []).append(key)
    graph, observations, boundaries = {}, {}, {}
    external = None if context is None else context["external_context"]
    for key in sorted(symbols):
        symbol = symbols[key]
        deps, gaps = set(), set()
        local = ["ir-symbol", key, symbol["kind"], symbol["sha256"]]
        if symbol["kind"] == "extern":
            local.append(external)
            gaps.add("unbound_foreign_implementation")
        for target in symbol["calls"]:
            name = name_key(target)
            candidates = providers.get(name, [])
            if len(candidates) == 1:
                deps.add(candidates[0])
            else:
                # Empty module is a synthetic namespace, never a provider.
                stub = ("", name)
                deps.add(stub)
                if stub not in boundaries:
                    reason = "ambiguous_ir_target" if candidates else "unobserved_ir_target"
                    boundaries[stub] = {"symbol": target, "candidates": [list(k) for k in candidates],
                                        "reason": reason}
                    graph[stub] = set(candidates)
                    observations[stub] = (["ir-boundary", name, reason, external], {reason})
        graph[key] = deps
        observations[key] = (local, gaps)
    identities = dependency_fingerprints(
        graph, observations, context=[index["encoding"], None if context is None else context["tool_key"]],
        domain="observed-ir-symbol", digest=digest)
    return symbols, boundaries, identities


def executable_identities(index, *, context=None):
    """Transitive named-target identities, not equivalence of executions."""
    if index is None:
        return {"available": False, "qualification_evidence": False}
    validate_index(index["modules"], index)
    symbols, boundaries, identities = _identity_graph(index, context)
    return {"available": True, "advisory": True, "qualification_evidence": False,
            "identity_scope": "observed-ir-named-target-graph",
            "unobserved_semantics": ["dynamic_application_targets", "initialization_effects",
                                     "native_lowering_and_runtime", "generated_source_origin"],
            "context_bound": context is not None and context["external_context"] is not None,
            "component_count": len({r["component"] for r in identities.values()}),
            "symbols": [{"module": k[0], "symbol": symbols[k]["symbol"],
                         "declaration": symbols[k]["declaration"], **identities[k]}
                        for k in sorted(symbols)],
            "boundary": [{**boundaries[k], **identities[k]} for k in sorted(boundaries)]}
