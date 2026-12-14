"""Strict operational configuration shared by local tooling and hosted CI."""
import argparse
import os
from pathlib import Path
import tomllib

CONFIG_PATH = Path(__file__).resolve().parents[2] / "gir.toml"

# Inclusive bounds; runner is restricted to supported hosted Linux environments.
# No acceptance criteria, proof options or evidence trust policy are configurable.
SCHEMA = {
    "replay": {"jobs": (1, 256), "history_limit": (0, 1000000),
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


def get(section, key):
    return load()[section][key]


def replay_jobs(environ=None, cpu_count=None):
    """Preserve the explicit environment override and cap the default by CPUs."""
    environ = os.environ if environ is None else environ
    if "GIR_REPLAY_JOBS" in environ:
        jobs = int(environ["GIR_REPLAY_JOBS"])
        if not 1 <= jobs <= SCHEMA["replay"]["jobs"][1]:
            raise ValueError("GIR_REPLAY_JOBS must be between 1 and 256")
        return jobs
    cpu_count = (os.cpu_count() or 1) if cpu_count is None else cpu_count
    return min(get("replay", "jobs"), max(1, cpu_count))


def ci_outputs(data):
    """Only validated scalar values are emitted into GitHub's output file."""
    validate(data)
    return {f"{section}_{key}": value for section, fields in data.items()
            for key, value in fields.items()}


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
