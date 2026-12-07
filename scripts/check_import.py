"""Verify exact-byte migration against the source Git blob IDs."""
import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
manifest = json.loads((root / "evidence/source-import.json").read_text())
for entry in manifest["files"]:
    data = (root / entry["path"]).read_bytes()
    actual = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    if actual != entry["blob"]:
        raise SystemExit(f"Source blob mismatch: {entry['path']}: {actual} != {entry['blob']}")
print(f"Verified {len(manifest['files'])} source blobs")
