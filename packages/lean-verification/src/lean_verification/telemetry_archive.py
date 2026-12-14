"""Append-only Git archive for advisory measurements, separate from proof validity."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

from .replay_cache import digest as fingerprint
from .telemetry import (DATABASE, MAX_ROWS, Observation, Telemetry,
                        bounded_bytes, json_source, read_database)

BRANCH = "verification-telemetry"
SCHEMA = 1
CHECKPOINT = "checkpoint.json"
BOOTSTRAP = "sources/history.json"
# Leave room for newly collected measurements and independent cache histories.
ACTIVE_ROWS = MAX_ROWS // 2
HEX = re.compile(r"[0-9a-f]{64}")


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def json_bytes(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()


def add_rows(target, rows):
    for row in rows:
        old = target.get(row[0])
        if old is not None and old != row:
            raise ValueError("archive identity conflict")
        target[row[0]] = row


def validate_ledger(row):
    if (len(row) != 3 or not isinstance(row[0], str) or not HEX.fullmatch(row[0])
            or row[1] not in {"legacy-json", "historical-log"}
            or type(row[2]) is not int or not 0 <= row[2] <= MAX_ROWS):
        raise ValueError("invalid archived import record")
    return tuple(row)


def load_archive(root):
    root = Path(root)
    cp = json.loads(bounded_bytes(root / CHECKPOINT))
    if (not isinstance(cp, dict) or set(cp) != {"schema", "bootstrap", "batches", "observations", "imports"}
            or type(cp["schema"]) is not int or cp["schema"] != SCHEMA
            or not isinstance(cp["batches"], list)):
        raise ValueError("unsupported archive checkpoint")
    bootstrap = cp["bootstrap"]
    if (not isinstance(bootstrap, dict)
            or set(bootstrap) != {"path", "git_blob", "observations"}
            or bootstrap["path"] != BOOTSTRAP
            or git_blob(bounded_bytes(root / BOOTSTRAP)) != bootstrap["git_blob"]):
        raise ValueError("bootstrap source identity mismatch")
    rows, imports = json_source(root / BOOTSTRAP, "historical-log")
    if len(rows) != bootstrap["observations"]:
        raise ValueError("bootstrap observation count mismatch")
    observations = {}
    ledger = {}
    add_rows(observations, rows)
    add_rows(ledger, imports)
    seen = set()
    for digest in cp["batches"]:
        if not isinstance(digest, str) or not HEX.fullmatch(digest) or digest in seen:
            raise ValueError("invalid archive batch identity")
        seen.add(digest)
        raw = bounded_bytes(root / "batches" / (digest + ".json"))
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError("archive batch content mismatch")
        batch = json.loads(raw)
        if (not isinstance(batch, dict) or set(batch) != {"schema", "observations", "imports"}
                or type(batch["schema"]) is not int or batch["schema"] != SCHEMA):
            raise ValueError("unsupported archive batch")
        if max(len(batch["observations"]), len(batch["imports"])) > MAX_ROWS:
            raise ValueError("archive batch exceeds row limit")
        for record in batch["observations"]:
            row = tuple(record)
            if len(row) != 9 or Observation(*row[1:]).row() != row:
                raise ValueError("invalid archived observation")
            if row[0] in observations:
                raise ValueError("duplicate observation across archive batches")
            add_rows(observations, [row])
        for record in batch["imports"]:
            row = validate_ledger(record)
            if row[0] in ledger:
                raise ValueError("duplicate migration record across archive batches")
            add_rows(ledger, [row])
    if (type(cp["observations"]) is not int or type(cp["imports"]) is not int
            or (len(observations), len(ledger)) != (cp["observations"], cp["imports"])):
        raise ValueError("archive checkpoint reconciliation failed")
    return cp, observations, ledger


def append_archive(root, bank):
    """Write only new rows. The caller commits and pushes the Git tree atomically."""
    root = Path(root)
    cp, old_rows, old_imports = load_archive(root)
    rows, imports = read_database(Path(bank) / DATABASE)
    new_rows = {}
    new_imports = {}
    for existing, incoming, delta in ((old_rows, rows, new_rows),
                                      (old_imports, imports, new_imports)):
        for row in incoming:
            if row[0] in existing:
                if existing[row[0]] != row:
                    raise ValueError("archive measurement conflict")
            else:
                add_rows(delta, [row])
    if not new_rows and not new_imports:
        return cp
    data = json_bytes({"schema": SCHEMA, "observations": sorted(new_rows.values()),
                       "imports": sorted(new_imports.values())})
    digest = hashlib.sha256(data).hexdigest()
    directory = root / "batches"
    directory.mkdir(exist_ok=True)
    path = directory / (digest + ".json")
    if path.exists():
        raise ValueError("unexpected existing batch")
    path.write_bytes(data)
    cp["batches"].append(digest)
    cp["observations"] += len(new_rows)
    cp["imports"] += len(new_imports)
    (root / CHECKPOINT).write_bytes(json_bytes(cp))
    actual, observations, ledger = load_archive(root)
    add_rows(old_rows, new_rows.values())
    add_rows(old_imports, new_imports.values())
    if actual != cp or observations != old_rows or ledger != old_imports:
        raise ValueError("archive append reconciliation failed")
    return cp


def restore_archive(root, bank, limit=ACTIVE_ROWS):
    """Reconstruct the bounded scheduler projection; never remove archived rows."""
    if not 1 <= limit <= ACTIVE_ROWS:
        raise ValueError("invalid active telemetry limit")
    cp, rows, ledger = load_archive(root)
    # Timestamp-free legacy rows sort behind observations with known dates.
    # Retain the newest observations in the active projection; archive retains all.
    recent = sorted(rows.values(), key=lambda row: (row[7] or "", row[0]), reverse=True)[:limit]
    imports = sorted(ledger.values())[:limit]
    bank = Path(bank)
    if (bank / DATABASE).exists():
        raise ValueError("restore destination must not contain an existing database")
    store = Telemetry()
    store.merge(recent, imports)
    store.publish(bank)
    actual_rows, actual_imports = read_database(bank / DATABASE)
    if set(actual_rows) != set(recent) or set(actual_imports) != set(imports):
        raise ValueError("archive restore reconciliation failed")
    return {"archived_observations": cp["observations"], "restored_observations": len(recent),
            "archive_only_observations": cp["observations"] - len(recent),
            "archived_imports": cp["imports"], "restored_imports": len(imports),
            "checkpoint_sha256": fingerprint(cp)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("restore", "append", "audit"))
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--bank", type=Path)
    args = parser.parse_args()
    if args.command == "audit":
        result, _, _ = load_archive(args.archive)
    elif args.bank is None:
        parser.error("--bank required")
    elif args.command == "restore":
        result = restore_archive(args.archive, args.bank)
    else:
        result = append_archive(args.archive, args.bank)
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
