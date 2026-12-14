"""Strict operational configuration shared by local tooling and hosted CI."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import tomllib
from .resources import PUBLIC_RUNNER_CPUS, public_hosted_runner

CONFIG_NAME = "gir.toml"
CONFIG_PATH = Path(__file__).resolve().parents[2] / CONFIG_NAME

# Inclusive bounds; runner is restricted to supported hosted Linux environments.
# No acceptance criteria, proof options or evidence trust policy are configurable.
SCHEMA = {
    "replay": {"jobs": (1, 256), "memory_per_worker_mib": (256, 1048576),
               "memory_reserve_mib": (0, 1048576), "history_limit": (0, 1000000),
               "incremental_history_limit": (0, 1000000)},
    "cache": {"retention_days": (1, 90), "compression_level": (0, 9)},
    "snapshot": {"retention_days": (1, 90), "compression_level": (0, 9)},
    "verification": {"full_timeout_minutes": (1, 360),
                     "incremental_timeout_minutes": (1, 360),
                     "promotion_timeout_minutes": (1, 360)},
    "ci": {"runner": ("ubuntu-24.04", "ubuntu-latest")},
    "receipts": {"lookup_timeout_seconds": (1, 3600)},
    "evidence": {"download_timeout_seconds": (1, 3600)},
    "inspection": {"poll_seconds": (1, 3600)},
    "dependencies": {"download_retries": (0, 20)},
}


# Explicit opt-out: these fields affect scheduling, storage or availability,
# never the validity of a successful kernel result. New fields are identity-
# bearing until separately reviewed and placed in this set.
OPERATIONAL_ONLY = {
    ("replay", "jobs"), ("replay", "history_limit"),
    ("replay", "memory_per_worker_mib"), ("replay", "memory_reserve_mib"),
    ("replay", "incremental_history_limit"),
    ("cache", "retention_days"), ("cache", "compression_level"),
    ("snapshot", "retention_days"), ("snapshot", "compression_level"),
    ("verification", "full_timeout_minutes"),
    ("verification", "incremental_timeout_minutes"),
    ("verification", "promotion_timeout_minutes"),
    ("receipts", "lookup_timeout_seconds"),
    ("evidence", "download_timeout_seconds"),
    ("inspection", "poll_seconds"), ("dependencies", "download_retries"),
}


def validate(data):
    if set(data) != set(SCHEMA):
        raise ValueError("gir.toml: missing or unknown configuration sections")
    for section, fields in SCHEMA.items():
        table = data[section]
        if not isinstance(table, dict) or set(table) != set(fields):
            raise ValueError(f"gir.toml: missing or unknown settings in {section}")
        for key, bounds in fields.items():
            value = table[key]
            if isinstance(bounds[0], int):
                valid = type(value) is int and bounds[0] <= value <= bounds[1]
            else:
                valid = type(value) is str and value in bounds
            if not valid:
                raise ValueError(f"gir.toml: invalid {section}.{key}: {value!r}")
    return data


def load(path=CONFIG_PATH):
    with Path(path).open("rb") as stream:
        return validate(tomllib.load(stream))


def compatibility_key(data):
    """Canonical identity projection; format/comments and reviewed knobs vanish."""
    validate(data)
    identity = {section: {key: value for key, value in fields.items()
                          if (section, key) not in OPERATIONAL_ONLY}
                for section, fields in data.items()}
    return hashlib.sha256(json.dumps(identity, sort_keys=True,
                                     separators=(",", ":")).encode()).hexdigest()


def operational_delta(old, new):
    """Both complete documents must be valid and identity-equivalent."""
    try:
        return (compatibility_key(tomllib.loads(old)) ==
                compatibility_key(tomllib.loads(new)))
    except (ValueError, TypeError):
        return False


def get(section, key):
    return load()[section][key]


def replay_jobs(environ=None, cpu_count=None):
    """Respect hosted CPU allocation even for overrides; retain local overrides."""
    environ = os.environ if environ is None else environ
    cpu_count = (os.cpu_count() or 1) if cpu_count is None else cpu_count
    capacity = max(1, cpu_count)
    hosted = public_hosted_runner(environ)
    if hosted:
        capacity = min(capacity, PUBLIC_RUNNER_CPUS)
    if "GIR_REPLAY_JOBS" in environ:
        jobs = int(environ["GIR_REPLAY_JOBS"])
        if not 1 <= jobs <= SCHEMA["replay"]["jobs"][1]:
            raise ValueError("GIR_REPLAY_JOBS must be between 1 and 256")
        return min(jobs, capacity) if hosted else jobs
    return min(get("replay", "jobs"), capacity)


def ci_outputs(data):
    """Only validated scalar values are emitted into GitHub's output file."""
    validate(data)
    outputs = {f"{section}_{key}": value for section, fields in data.items()
               for key, value in fields.items()}
    outputs["compatibility_key"] = compatibility_key(data)
    return outputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--get", nargs=2, metavar=("SECTION", "KEY"))
    parser.add_argument("--github-output", action="store_true")
    args = parser.parse_args()
    data = load()
    if args.get:
        section, key = args.get
        print(data[section][key])
    elif args.github_output:
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as stream:
            for name, value in ci_outputs(data).items():
                stream.write(f"{name}={value}\n")
    else:
        print("Operational configuration valid")


if __name__ == "__main__":
    main()
