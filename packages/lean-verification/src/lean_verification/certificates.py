"""Canonical serialization envelope for authority-bearing GIR certificates.

A valid envelope is not a proof of successful verification: each consumer
must check its kind-specific identity, payload, and provenance.
"""
import json

SCHEMA = 3
RECEIPT_FILE = "receipt.json"


def certificate(kind, subject, evidence):
    return dict(schema=SCHEMA, kind=kind, subject=subject, evidence=evidence)


def valid_shape(record, kind, subject_fields, evidence_fields):
    return (isinstance(record, dict)
            and set(record) == {"schema", "kind", "subject", "evidence"}
            and type(record["schema"]) is int and record["schema"] == SCHEMA
            and record["kind"] == kind
            and isinstance(record["subject"], dict)
            and set(record["subject"]) == subject_fields
            and isinstance(record["evidence"], dict)
            and set(record["evidence"]) == evidence_fields)


def json_bytes(data):
    return (json.dumps(data, sort_keys=True, separators=(",", ":"),
                       allow_nan=False) + "\n").encode()


def decode_json(data):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError("duplicate certificate field: " + key)
            result[key] = value
        return result

    def invalid_constant(value):
        raise ValueError("non-JSON certificate constant: " + value)

    return json.loads(data, object_pairs_hook=unique, parse_constant=invalid_constant)
