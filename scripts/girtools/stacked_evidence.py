"""Recover a qualified parent PR bank across GitHub's cache scope boundary."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile
import zipfile
from .receipts import bank_name, find_qualified_receipt, git
from .config import get


def find_parent_bank(repo, parent, tree):
    """Require an exact parent tree and a successful same-repository proof job."""
    receipt = find_qualified_receipt(repo, parent, tree, "focused", require_bank=True)
    if receipt is None:
        return None
    return receipt["evidence"]["run_id"], bank_name(receipt["evidence"]["attempt"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    if out.exists():
        raise SystemExit('parent evidence destination must not exist')
    try:
        event = json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_text())
        pr = event['pull_request']
        repo = os.environ['GITHUB_REPOSITORY']
        if pr['head']['repo']['full_name'] != repo or pr['base']['ref'] == 'main':
            return
        parent = git('rev-parse', 'HEAD^1')
        tree = git('rev-parse', 'HEAD^1^{tree}')
        found = find_parent_bank(repo, parent, tree)
        if found is None:
            print('No qualified parent bank; ordinary cache/miss path remains available.')
            return
        rid, name = found
        out.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=out.parent, prefix='parent-bank-') as tmp:
            stage = Path(tmp)/'bank'
            subprocess.run(['gh','run','download',str(rid),'--repo',repo,'--name',name,'--dir',str(stage)],
                           check=True, timeout=get('evidence', 'download_timeout_seconds'))
            stage.rename(out)
        print(f'Recovered exact qualified parent bank from run {rid}')
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError, zipfile.BadZipFile) as exc:
        print(f'Parent bank unavailable ({type(exc).__name__}); checking missing modules normally.')


if __name__ == '__main__':
    main()
