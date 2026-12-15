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


def collect_index(modules, rows, records, objects):
    """Fingerprint each typed native observation; keep only the index and hashes.

    Artifact bytes stay in the ordinary qualification evidence bank. Exact
    names are linked only within the observed owning module. Generated symbols
    without a kernel declaration remain independently addressable.
    """
    index = {"encoding": 1, "modules": {}}
    links = exact_links(rows)
    symbols = {m: [] for m in modules}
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


def compare_index(before, after):
    """Direct symbol changes, distinct from logical or executable equivalence."""
    if before is None or after is None:
        return {"available": False, "old_observed": before is not None, "new_observed": after is not None}
    def symbols(index):
        return {(m, name_key(s["symbol"])): s for m, r in index["modules"].items() for s in r["symbols"]}
    a, b = symbols(before), symbols(after)
    def describe(key, records):
        return {"module": key[0], **records[key]}
    return {"available": True, "added": [describe(k, b) for k in sorted(b.keys() - a.keys())],
            "removed": [describe(k, a) for k in sorted(a.keys() - b.keys())],
            "changed": [{"old": describe(k, a), "new": describe(k, b)} for k in sorted(a.keys() & b.keys())
                        if a[k] != b[k]],
            "changed_artifact_modules": [m for m in sorted(before["modules"].keys() & after["modules"].keys())
                if before["modules"][m]["artifacts"] != after["modules"][m]["artifacts"]],
            "qualification_evidence": False}
