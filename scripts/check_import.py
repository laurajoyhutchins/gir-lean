"""Verify historical source snapshots and imported blob identities."""
import hashlib
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
manifests = [root / "evidence/source-import.json", *sorted(root.glob("research/*/source-import.json"))]
for path in manifests:
    manifest = json.loads(path.read_text())
    baseline = manifest.get("baseline_commit")
    for entry in manifest["files"]:
        if baseline:
            data = subprocess.check_output(["git", "show", f"{baseline}:{entry['path']}"], cwd=root)
        else:
            data = (root / entry["path"]).read_bytes()
        actual = hashlib.sha1(b"blob " + str(len(data)).encode() + bytes([0]) + data).hexdigest()
        if actual != entry["blob"]:
            raise SystemExit(f"Source blob mismatch: {entry['path']}: {actual} != {entry['blob']}")
    print(f"Verified {len(manifest['files'])} source blobs in {path.relative_to(root)}")
