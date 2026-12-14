"""Parent-bank provenance tests, with the hosted API mocked."""
import io
import json
import unittest
from unittest.mock import patch
import zipfile
from girtools.stacked_evidence import find_parent_bank
from lean_verification.certificates import certificate


class ParentBankTests(unittest.TestCase):
    def test_parent_provenance(self):
        repo = 'owner/repo'
        parent, tree = 'a'*40, 'b'*40
        receipt = certificate("qualification",
                              dict(commit='d'*40, base='c'*40, head=parent, tree=tree),
                              dict(mode='full', run_id=7, attempt=1))
        run = dict(id=7, run_attempt=1, head_sha=parent, event='pull_request',
                   path='.github/workflows/kernel.yml', status='completed',
                   conclusion='success', head_repository={'full_name':repo})
        jobs = [{'name':'kernel','status':'completed','conclusion':'success'},
                {'name':'incremental','status':'completed','conclusion':'skipped'},
                {'name':'GIR verification','status':'completed','conclusion':'success'}]
        artifacts = [{'name':'gir-qualification','id':8,'expired':False},
                     {'name':'gir-replay-cache-1','id':9,'expired':False}]
        def try_bank(run=run, receipt=receipt, jobs=jobs, artifacts=artifacts):
            blob = io.BytesIO()
            with zipfile.ZipFile(blob, 'w') as z:
                z.writestr('qualification.json', json.dumps(receipt))
            def api(_repo, path):
                if 'actions/workflows/kernel.yml/' in path:
                    return json.dumps({'workflow_runs':[run]})
                if path.endswith('/zip'):
                    return blob.getvalue()
                if '/jobs?' in path:
                    return json.dumps({'jobs':jobs})
                return json.dumps({'artifacts':artifacts})
            with patch('girtools.receipts.api', side_effect=api):
                return find_parent_bank(repo,parent,tree)
        self.assertEqual(try_bank(),(7,'gir-replay-cache-1'))
        self.assertIsNone(try_bank(receipt={**receipt, 'subject': {**receipt['subject'], 'tree':'d'*40}}))
        self.assertIsNone(try_bank(receipt={**receipt, 'evidence': {**receipt['evidence'], 'attempt':2}}))
        self.assertIsNone(try_bank(run={**run,'head_repository':{'full_name':'fork/repo'}}))
        self.assertIsNone(try_bank(jobs=[{**jobs[0],'conclusion':'skipped'}]))
        self.assertIsNone(try_bank(artifacts=artifacts[:1]))
        self.assertIsNone(try_bank(receipt={**receipt,'schema':1}))
        self.assertIsNone(try_bank(jobs=jobs[:2]))


if __name__ == '__main__':
    unittest.main()
