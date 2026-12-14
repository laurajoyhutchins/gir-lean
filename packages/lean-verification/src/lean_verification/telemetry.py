"""Transactional migration and storage of advisory replay measurements.

No telemetry record is a qualification receipt or an input to receipt validity.
"""
import argparse
from contextlib import closing
from dataclasses import dataclass, astuple
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import statistics
import uuid
from datetime import datetime, timezone

from .replay_cache import digest as fingerprint
from .resources import Cost

DATABASE = "replay-costs.sqlite3"
LEGACY = "replay-costs.json"
SCHEMA = 1
SEED = None  # project-specific historical sources are supplied by adapters
MAX_BYTES = 64 * 1024**2
MAX_ROWS = 100000
MODULE = re.compile(r"[^\s/\\]{1,512}")
HEX = re.compile(r"[0-9a-f]{64}")
COLUMNS = ("id", "source", "module", "duration_ms", "memory_mib",
           "module_key", "environment", "observed_at", "kind")
FIELDS = COLUMNS[1:]
DDL = (
    """CREATE TABLE observations (
        id TEXT PRIMARY KEY, source TEXT NOT NULL, module TEXT NOT NULL,
        duration_ms INTEGER NOT NULL CHECK(duration_ms BETWEEN 1 AND 86400000),
        memory_mib INTEGER CHECK(memory_mib BETWEEN 1 AND 1048576),
        module_key TEXT, environment TEXT, observed_at TEXT,
        kind TEXT NOT NULL CHECK(kind IN ('legacy-json','historical-log','replay'))
    ) WITHOUT ROWID""",
    """CREATE TABLE imports (
        digest TEXT PRIMARY KEY, format TEXT NOT NULL,
        row_count INTEGER NOT NULL CHECK(row_count >= 0)
    ) WITHOUT ROWID""",
    "CREATE INDEX observations_module ON observations(module, module_key)",
)


@dataclass(frozen=True)
class Observation:
    source: str
    module: str
    duration_ms: int
    memory_mib: int | None
    module_key: str | None
    environment: str | None
    observed_at: str | None
    kind: str

    def validate(self):
        if (not isinstance(self.source, str) or not 1 <= len(self.source) <= 512
                or not isinstance(self.module, str) or not MODULE.fullmatch(self.module)
                or type(self.duration_ms) is not int or not 1 <= self.duration_ms <= 86400000
                or (self.memory_mib is not None and
                    (type(self.memory_mib) is not int or not 1 <= self.memory_mib <= 1048576))
                or (self.module_key is not None and
                    (not isinstance(self.module_key, str) or not HEX.fullmatch(self.module_key)))
                or (self.environment is not None and
                    (not isinstance(self.environment, str) or not HEX.fullmatch(self.environment)))
                or (self.observed_at is not None and
                    (not isinstance(self.observed_at, str) or len(self.observed_at) > 64))
                or self.kind not in {"legacy-json", "historical-log", "replay"}):
            raise ValueError("invalid measurement")
        if self.kind == "replay" and (self.module_key is None or self.environment is None
                                     or self.observed_at is None):
            raise ValueError("new measurements require complete provenance")
        if self.kind != "replay" and (self.module_key is not None or self.environment is not None):
            raise ValueError("historical measurements cannot acquire invented provenance")
        return self

    def row(self):
        self.validate()
        fields = astuple(self)
        return (fingerprint(fields), *fields)


def duration_ms(seconds):
    if type(seconds) not in (int, float) or not 0 < seconds <= 86400:
        raise ValueError("invalid duration")
    return max(1, round(seconds * 1000))


def bounded_bytes(path):
    path = Path(path)
    if path.is_symlink() or not path.is_file() or path.stat().st_size > MAX_BYTES:
        raise ValueError(f"unsupported telemetry source: {path.name}")
    return path.read_bytes()


def json_source(path, kind):
    raw = bounded_bytes(path)
    data = json.loads(raw)
    if type(data.get("schema")) is not int or data["schema"] != 1:
        raise ValueError("unsupported historical schema")
    rows = []
    if kind == "legacy-json":
        # Copies of an old last-value profile are not independent observations.
        for module, item in data["modules"].items():
            rows.append(Observation("legacy-unattributed", module, duration_ms(item["seconds"]),
                                    item.get("memory_mib"), None, None, None, kind))
    elif kind == "historical-log":
        for batch in data["batches"]:
            source = batch["source"] + ":head:" + batch["head_sha"]
            for item in batch["rows"]:
                rows.append(Observation(source, item["module"], item["duration_ms"],
                                        item["memory_mib"], None, None,
                                        item["observed_at"], kind))
    else:
        raise ValueError("unknown historical input format")
    if len(rows) > MAX_ROWS:
        raise ValueError("too many historical rows")
    checked = [o.row() for o in rows]  # validate entire source before import
    digest = hashlib.sha256(raw).hexdigest()
    return checked, [(digest, kind, len(rows))]


def schema_check(conn):
    if conn.execute("PRAGMA user_version").fetchone()[0] != SCHEMA:
        raise ValueError("unsupported telemetry database schema")
    objects = conn.execute("SELECT type,name FROM sqlite_master WHERE name NOT LIKE 'sqlite_%'").fetchall()
    if set(objects) != {("table", "observations"), ("table", "imports"),
                        ("index", "observations_module")}:
        raise ValueError("unexpected telemetry database objects")
    for table, expected in (("observations", COLUMNS), ("imports", ("digest", "format", "row_count"))):
        actual = tuple(r[1] for r in conn.execute(f"PRAGMA table_info({table})"))
        if actual != expected:
            raise ValueError("unexpected telemetry database columns")


def read_database(path):
    path = Path(path)
    if path.is_symlink() or not path.is_file() or path.stat().st_size > MAX_BYTES:
        raise ValueError("unsupported telemetry database file")
    # Parent banks are immutable. Never attach imported databases to the writer.
    # Read-only mode observes SQLite locking and journal state; immutable=1
    # would be unsafe when a local writer or recovery journal exists.
    uri = path.resolve().as_uri() + "?mode=ro"
    with closing(sqlite3.connect(uri, uri=True)) as conn:
        conn.execute("PRAGMA trusted_schema=OFF")
        schema_check(conn)
        if conn.execute("PRAGMA quick_check").fetchone() != ("ok",):
            raise ValueError("corrupt telemetry database")
        rows = conn.execute("SELECT " + ",".join(COLUMNS) +
                            " FROM observations ORDER BY id LIMIT ?", (MAX_ROWS + 1,)).fetchall()
        imports = conn.execute("SELECT digest,format,row_count FROM imports ORDER BY digest LIMIT ?",
                               (MAX_ROWS + 1,)).fetchall()
    if max(len(rows), len(imports)) > MAX_ROWS:
        raise ValueError("telemetry database exceeds row budget")
    for row in rows:
        if Observation(*row[1:]).row() != row:
            raise ValueError("invalid observation identity")
    for digest, kind, count in imports:
        if (not isinstance(digest, str) or not HEX.fullmatch(digest)
                or kind not in {"legacy-json", "historical-log"}
                or type(count) is not int or not 0 <= count <= MAX_ROWS):
            raise ValueError("invalid migration ledger")
    return rows, imports


class Telemetry:
    def __init__(self):
        self.rows = {}
        self.imports = {}
        self.local_legacy = None
        self.rejected = []

    def merge(self, rows, imports):
        # Validate source-level conflicts before mutating the accumulated set.
        for row in rows:
            if row[0] in self.rows and self.rows[row[0]] != row:
                raise ValueError("conflicting measurement identity")
        for row in imports:
            if row[0] in self.imports and self.imports[row[0]] != row:
                raise ValueError("conflicting import identity")
        if max(len(self.rows.keys() | {r[0] for r in rows}),
               len(self.imports.keys() | {r[0] for r in imports})) > MAX_ROWS:
            raise ValueError("telemetry row budget exceeded; archive required")
        self.rows.update((r[0], r) for r in rows)
        self.imports.update((r[0], r) for r in imports)

    def ingest(self, path, kind, *, local=False):
        path = Path(path)
        if not path.exists() and not path.is_symlink():
            return
        try:
            rows, ledger = read_database(path) if kind == "sqlite" else json_source(path, kind)
            self.merge(rows, ledger)
            if local and kind == "legacy-json":
                self.local_legacy = (path, ledger[0][0])
        except (OSError, ValueError, KeyError, TypeError, AttributeError, sqlite3.Error) as exc:
            self.rejected.append((path.name, str(exc)))
            print(f"Advisory telemetry source rejected ({path.name}): {exc}", flush=True)

    @classmethod
    def collect(cls, destination, parents=(), seed=SEED):
        store = cls()
        if seed is not None:
            store.ingest(seed, "historical-log")
        for bank in dict.fromkeys(Path(p).resolve() for p in parents):
            store.ingest(bank / DATABASE, "sqlite")
            store.ingest(bank / LEGACY, "legacy-json")
        if destination is not None:
            bank = Path(destination).resolve()
            store.ingest(bank / DATABASE, "sqlite")
            store.ingest(bank / LEGACY, "legacy-json", local=True)
        return store

    def estimates(self, keys, environment):
        groups = {}
        for row in self.rows.values():
            record = Observation(*row[1:])
            if record.module in keys:
                groups.setdefault(record.module, []).append(record)
        estimates = {}
        for module, group in groups.items():
            exact = [r for r in group if r.kind == "replay" and
                     r.module_key == keys[module] and r.environment == environment]
            comparable = [r for r in group if r.kind == "replay" and r.environment == environment]
            selected = exact or comparable or group
            # Older timing observations can inform priority. RSS from all
            # histories remains a conservative advisory estimate.
            rss = [r.memory_mib for r in group if r.memory_mib is not None]
            estimates[module] = Cost(statistics.median(r.duration_ms for r in selected) / 1000,
                                     max(rss, default=None))
        return estimates

    def record(self, measurements, keys, environment, source):
        stamp = datetime.now(timezone.utc).isoformat()
        rows = [Observation(source, name, duration_ms(cost.seconds), cost.memory_mib,
                            keys[name], environment, stamp, "replay").row()
                for name, cost in measurements.items()]
        self.merge(rows, [])

    def publish(self, bank):
        bank = Path(bank)
        bank.mkdir(parents=True, exist_ok=True)
        path = bank / DATABASE
        if path.is_symlink():
            raise ValueError("refusing symlink telemetry database")
        with closing(sqlite3.connect(path, timeout=30)) as conn:
            conn.execute("PRAGMA trusted_schema=OFF")
            conn.execute("PRAGMA journal_mode=DELETE")
            conn.execute("PRAGMA synchronous=FULL")
            with conn:
                conn.execute("BEGIN IMMEDIATE")
                if conn.execute("PRAGMA user_version").fetchone()[0] == 0:
                    if conn.execute("SELECT 1 FROM sqlite_master LIMIT 1").fetchone():
                        raise ValueError("unrecognized existing telemetry database")
                    for statement in DDL:
                        conn.execute(statement)
                    conn.execute(f"PRAGMA user_version={SCHEMA}")
                schema_check(conn)
                conn.executemany("INSERT OR IGNORE INTO observations VALUES (?,?,?,?,?,?,?,?,?)",
                                 self.rows.values())
                conn.executemany("INSERT OR IGNORE INTO imports VALUES (?,?,?)",
                                 self.imports.values())
                # Reconcile every migrated row and its source ledger before commit.
                for row in self.rows.values():
                    if conn.execute("SELECT * FROM observations WHERE id=?", (row[0],)).fetchone() != row:
                        raise ValueError("measurement reconciliation failed")
                for row in self.imports.values():
                    if conn.execute("SELECT * FROM imports WHERE digest=?", (row[0],)).fetchone() != row:
                        raise ValueError("migration ledger reconciliation failed")
                for table in ("observations", "imports"):
                    if conn.execute(f"SELECT count(*) FROM {table}").fetchone()[0] > MAX_ROWS:
                        raise ValueError("telemetry row budget exceeded; archive required")
        # Verify the committed state through a fresh read-only connection.
        # A ledger and all observations must survive actual database reopen.
        committed_rows, committed_imports = read_database(path)
        if not self.rows.items() <= {r[0]: r for r in committed_rows}.items():
            raise ValueError("committed measurement reconciliation failed")
        if not self.imports.items() <= {r[0]: r for r in committed_imports}.items():
            raise ValueError("committed import reconciliation failed")
        # Delete only the exact successfully migrated local file; parents
        # remain immutable and rejected inputs remain available for repair.
        if self.local_legacy is not None:
            legacy, digest = self.local_legacy
            if legacy.exists() and hashlib.sha256(bounded_bytes(legacy)).hexdigest() == digest:
                legacy.unlink()


def run_source():
    if os.environ.get("GITHUB_ACTIONS") == "true":
        return "github:" + ":".join(os.environ.get(k, "") for k in
                                    ("GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB"))
    return "local:" + uuid.uuid4().hex


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bank", type=Path, required=True)
    parser.add_argument("--from-bank", type=Path, action="append", default=[])
    parser.add_argument("--seed", type=Path)
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args()
    store = Telemetry.collect(args.bank, args.from_bank, seed=args.seed)
    print(json.dumps({"observations": len(store.rows), "sources": len(store.imports),
                      "rejected": store.rejected}, indent=2))
    if store.rejected:
        raise SystemExit("migration rejected inputs; no changes made")
    if not args.dry_run:
        store.publish(args.bank)
        rows, imports = read_database(args.bank / DATABASE)
        print(json.dumps({"committed_observations": len(rows),
                          "committed_sources": len(imports),
                          "schema": SCHEMA,
                          "observations_sha256": fingerprint(rows),
                          "imports_sha256": fingerprint(imports)}, sort_keys=True))


if __name__ == "__main__":
    main()
