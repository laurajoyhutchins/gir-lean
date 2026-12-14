"""Stable artifact names and explicit cache/receipt compatibility metadata."""
import argparse
import hashlib
import json
import os
import re
from lean_verification.evidence_metadata import MODULE_RECEIPT_SCHEMA, MODULE_RECEIPT_FILE

QUALIFICATION_SCHEMA = 2
CACHE_SCHEMAS = {"replay": 1, "lake": 2, "dependencies": 1, "release": 1}
CACHE_NAMES = {"replay": "gir-replay", "lake": "gir-qualified-lake",
               "dependencies": "gir-deps", "release": "gir-lean"}
QUALIFICATION_NAME = "gir-qualification"
QUALIFICATION_FILE = "qualification.json"
REPLAY_BANK_NAME = "gir-replay-cache"


def fingerprint(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True,
                                     separators=(",", ":")).encode()).hexdigest()


def cache_identity(kind, inputs):
    return {"kind": kind, "schema": CACHE_SCHEMAS[kind], "inputs": inputs}


def cache_prefix(kind, inputs):
    return f"{CACHE_NAMES[kind]}-{fingerprint(cache_identity(kind, inputs))}-"


def bank_name(attempt):
    # The attempt is an instance identifier, not a schema version.
    if type(attempt) is not int or attempt < 1:
        raise ValueError("invalid replay bank attempt")
    return f"{REPLAY_BANK_NAME}-{attempt}"


def digest_value(value):
    if not re.fullmatch(r"[0-9a-f]{64}", value):
        raise ValueError("invalid cache identity digest")
    return value


def hosted_keys(platform, compatibility, lake_inputs, replay_inputs, sources,
                run_id, attempt):
    if platform != "Linux-X64":
        raise ValueError("unsupported hosted cache platform")
    if type(run_id) is not int or run_id < 1:
        raise ValueError("invalid hosted run identity")
    common = {"platform": platform, "configuration": digest_value(compatibility)}
    lake = cache_prefix("lake", {**common, "execution": digest_value(lake_inputs)})
    replay = cache_prefix("replay", {**common, "execution": digest_value(replay_inputs),
                                     "module_receipt_schema": MODULE_RECEIPT_SCHEMA})
    sources = digest_value(sources)
    bank = bank_name(attempt)
    return {"lake_key": lake + sources, "lake_prefix": lake,
            "replay_key": f"{replay}{sources}-{run_id}-{attempt}",
            "replay_source_prefix": replay + sources + "-", "replay_prefix": replay,
            "bank_name": bank, "qualification_name": QUALIFICATION_NAME}


def dependency_keys(platform, lock, roots):
    prefix = cache_prefix("dependencies", {"platform": platform,
                                           "lock": digest_value(lock)})
    return {"key": prefix + digest_value(roots), "prefix": prefix}


def emit(outputs):
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as stream:
        for key, value in outputs.items():
            stream.write(f"{key}={value}\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("hosted", "dependencies", "bank-name"))
    parser.add_argument("--attempt", type=int)
    args = parser.parse_args()
    if args.mode == "hosted":
        emit(hosted_keys(os.environ["PLATFORM"], os.environ["COMPATIBILITY"],
                         os.environ["LAKE_INPUTS"], os.environ["REPLAY_INPUTS"],
                         os.environ["SOURCES"], int(os.environ["GITHUB_RUN_ID"]),
                         int(os.environ["GITHUB_RUN_ATTEMPT"])))
    elif args.mode == "dependencies":
        emit(dependency_keys(os.environ["PLATFORM"], os.environ["LOCK"],
                             os.environ["ROOTS_DIGEST"]))
    else:
        print(bank_name(args.attempt))


if __name__ == "__main__":
    main()
