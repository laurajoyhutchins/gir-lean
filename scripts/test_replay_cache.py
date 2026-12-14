"""Real Lean replay-cache regression; no Mathlib required."""
import os
import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from girtools.replay_cache import ReplayCache, module_keys
from girtools.metadata import MODULE_RECEIPT_SCHEMA, MODULE_RECEIPT_FILE

PLANNER=Path(__file__).parent/'girtools/lean/ReplayPlan.lean'

class CacheTests(unittest.TestCase):
    def test_real_kernel(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp); src=root/'src'; src.mkdir(); bank=root/'cache'
            names=['A','B','C']
            texts={'A':'module\npublic def x : Nat := 1\n','B':'module\npublic import A\npublic def y := x + 1\n','C':'def z : Nat := 2\n'}
            def run(context='ctx', fail=False, evidence_from=(), history_limit=1024):
                records={n:{'text':texts[n],'imports':['A'] if n=='B' else []} for n in names}
                keys=module_keys(context,records,names)
                cache=ReplayCache(bank,keys,PLANNER,evidence_from=evidence_from,history_limit=history_limit)
                with tempfile.TemporaryDirectory(dir=root) as d:
                    out=Path(d)
                    for n in names:
                        p=src/(n+'.lean');p.write_text(texts[n])
                        if n not in cache.missing: cache.restore(n,out)
                        else:
                            r=subprocess.run(['lean',f'--root={src}','-DwarningAsError=true','-o',str(out/(n+'.olean')),str(p)],env=dict(os.environ,LEAN_PATH=str(out)),capture_output=True,text=True)
                            if r.returncode:
                                if fail:return cache.missing
                                self.fail(r.stdout+r.stderr)
                    check=src/'Check.lean';check.write_text('import B\n#eval y\n')
                    subprocess.run(['lean',str(check)], env=dict(os.environ,LEAN_PATH=str(out)),check=True,capture_output=True,text=True)
                    cache.publish(out)
                return cache.missing
            self.assertEqual(run(),set(names))
            self.assertEqual(run(),set())
            texts['A']='module\npublic def x : Nat := 2\n'
            self.assertEqual(run(),{'A','B'})
            self.assertEqual(run(),set())
            records={n:{'text':texts[n],'imports':['A'] if n=='B' else []} for n in names}
            key=module_keys('ctx',records,names)['C']
            receipt_path = bank/key/MODULE_RECEIPT_FILE
            original = json.loads(receipt_path.read_text())
            self.assertEqual(original['schema'], MODULE_RECEIPT_SCHEMA)
            for malformed in ({k: v for k, v in original.items() if k != 'schema'},
                              {**original, 'schema': MODULE_RECEIPT_SCHEMA + 1},
                              {**original, 'schema': True}):
                receipt_path.write_text(json.dumps(malformed))
                self.assertEqual(run(), {'C'})
            (bank/key/'C.olean').write_bytes(b'corrupted')
            self.assertEqual(run(),{'C'})
            texts['B']='import A\ntheorem bad : False := by sorry\n'
            before=set(bank.iterdir());self.assertEqual(run(fail=True),{'B'});self.assertEqual(set(bank.iterdir()),before)
            texts['B']='module\npublic import A\npublic def y := x + 1\n'
            self.assertEqual(run(),set())
            # Returning to an older source version does not require a fresh check.
            texts['A']='module\npublic def x : Nat := 1\n'
            self.assertEqual(run(),set())
            # Independent banks: branch A changes A (and B), branch C changes C.
            basebank=root/'base'; shutil.copytree(bank,basebank)
            texts['A']='module\npublic def x : Nat := 3\n'
            self.assertEqual(run(),{'A','B'})
            left=root/'left'; shutil.copytree(bank,left)
            shutil.rmtree(bank); shutil.copytree(basebank,bank)
            texts['A']='module\npublic def x : Nat := 1\n'
            texts['C']='def z : Nat := 7\n'
            self.assertEqual(run(),{'C'})
            right=root/'right'; shutil.copytree(bank,right)
            texts['A']='module\npublic def x : Nat := 3\n'
            shutil.rmtree(bank)
            self.assertEqual(run(evidence_from=(left,right)),set())
            self.assertEqual(run(),set())
            self.assertEqual(run('new context'),set(names))
            self.assertEqual(run(history_limit=0),set())
            self.assertEqual(len(list(bank.iterdir())),len(names))

if __name__=='__main__': unittest.main()
