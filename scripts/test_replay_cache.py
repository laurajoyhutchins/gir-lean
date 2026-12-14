"""Real Lean replay-cache regression; no Mathlib required."""
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from girtools.replay_cache import ReplayCache, module_keys

PLANNER=Path(__file__).parent/'girtools/lean/ReplayPlan.lean'

class CacheTests(unittest.TestCase):
    def test_real_kernel(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp); src=root/'src'; src.mkdir(); bank=root/'cache'
            names=['A','B','C']
            texts={'A':'module\npublic def x : Nat := 1\n','B':'module\npublic import A\npublic def y := x + 1\n','C':'def z : Nat := 2\n'}
            def run(context='ctx', fail=False):
                records={n:{'text':texts[n],'imports':['A'] if n=='B' else []} for n in names}
                keys=module_keys(context,records,names)
                cache=ReplayCache(bank,keys,PLANNER)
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
            (bank/key/'C.olean').write_bytes(b'corrupted')
            self.assertEqual(run(),{'C'})
            texts['B']='import A\ntheorem bad : False := by sorry\n'
            before=set(bank.iterdir());self.assertEqual(run(fail=True),{'B'});self.assertEqual(set(bank.iterdir()),before)
            texts['B']='module\npublic import A\npublic def y := x + 1\n'
            self.assertEqual(run(),set())
            self.assertEqual(run('new context'),set(names))

if __name__=='__main__': unittest.main()
