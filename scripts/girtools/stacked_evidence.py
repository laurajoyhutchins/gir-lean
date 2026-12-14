"""Recover a qualified parent PR bank across GitHub's cache scope boundary."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile
from .receipts import WORKFLOWS, api, decode_receipt, git, matches


def find_parent_bank(repo, parent, tree):
    """Require an exact parent tree and a successful same-repository proof job."""
    if not re.fullmatch(r'[0-9a-f]{40}', parent):
        return None
    for mode, workflow in WORKFLOWS.items():
        runs = json.loads(api(repo, f'actions/workflows/{workflow}/runs?event=pull_request&head_sha={parent}&status=success&per_page=10'))
        for run in runs['workflow_runs']:
            if (run.get('head_repository') or {}).get('full_name') != repo:
                continue
            rid, attempt = run['id'], run['run_attempt']
            items = json.loads(api(repo, f'actions/runs/{rid}/artifacts?per_page=100'))['artifacts']
            items = {item['name']: item for item in items if not item['expired']}
            receipt_name = f'gir-qualification-{attempt}'
            bank_name = f'gir-replay-cache-{attempt}'
            if receipt_name not in items or bank_name not in items:
                continue
            receipt = decode_receipt(api(repo, f"actions/artifacts/{items[receipt_name]['id']}/zip"))
            jobs = json.loads(api(repo, f'actions/runs/{rid}/attempts/{attempt}/jobs?per_page=100'))['jobs']
            if matches(receipt, run, jobs, receipt.get('base'), parent, tree, 'focused'):
                return rid, bank_name
    return None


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
                           check=True, timeout=120)
            stage.rename(out)
        print(f'Recovered exact qualified parent bank from run {rid}')
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError, zipfile.BadZipFile) as exc:
        print(f'Parent bank unavailable ({type(exc).__name__}); checking missing modules normally.')


if __name__ == '__main__':
    main()
