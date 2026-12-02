#!/usr/bin/env python3
"""Runs only inside the one authorized outer compiler flock. Never acquire another lock."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import time

HERE=Path(__file__).resolve().parent
CHECKER=HERE.parent
ROOT=CHECKER.parents[1]
LEAN='/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
env=os.environ.copy()
env['LEAN_PATH']=str(HERE)+':'+(CHECKER/'algebra-port/docs/provenance/lean-path.txt').read_text().strip()
env['LEAN_SYSROOT']='/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.33.1'
manifest=CHECKER/'integration-preparation/current-closure/inputs-manifest.json'
support=json.loads(manifest.read_text())
stages=[
 ('tool',['-o','tool/Normalize.olean','tool/Normalize.lean'],[HERE/'tool/Normalize.lean'],[HERE/'tool/Normalize.olean']),
 ('normalize',['tool/Run.lean'],[HERE/'tool/Run.lean',HERE/'tool/Normalize.olean',CHECKER/'algebra-port/BrauerCounterexample/RightTokenClosure.lean'],[HERE/'normalized/BrauerCounterexample/RightTokenClosure.lean',HERE/'docs/edits.json']),
 ('normalize-support',['tool/RunSupport.lean'],[HERE/'tool/RunSupport.lean',HERE/'tool/Normalize.olean',manifest]+[ROOT/r['snapshot_path'] for r in support['modules'] if 'snapshot_path' in r],
  [ROOT/r[k] for r in support['modules'] if 'snapshot_path' in r for k in ['normalized_path','edits_path']]),
]
stages = stages[1:]  # Tool artifact already compiled and hash-bound.
for name,flags,inputs,outputs in stages:
 number=1
 while (HERE/f'logs/{name}-{number}.json').exists():number+=1
 path=HERE/f'logs/{name}-{number}.log'
 command=[LEAN,'-j1',*flags]
 input_hashes={str(p):sha(p) for p in inputs}
 start=time.time()
 (HERE/'docs/wave-phase.txt').write_text(name+'\n')
 with path.open('w') as out: result=subprocess.run(command,cwd=HERE,env=env,stdout=out,stderr=subprocess.STDOUT)
 record={'target':name,'command':command,'cwd':str(HERE),'LEAN_PATH':env['LEAN_PATH'],
  'exit_code':result.returncode,'wall_seconds':time.time()-start,'inputs_sha256':input_hashes,
  'outputs_sha256':{str(p):sha(p) for p in outputs if result.returncode==0 and p.exists()},
  'single_authorized_outer_flock':True,'no_inner_flock_or_lake':True,'log':str(path.relative_to(HERE))}
 (HERE/f'logs/{name}-{number}.json').write_text(json.dumps(record,indent=2)+'\n')
 print(name+': exit '+str(result.returncode),flush=True)
 print(path.read_text(),flush=True)
 if result.returncode: raise SystemExit(result.returncode)
# Source-only validation/assembly has no compiler invocation or lock acquisition.
for script in ['check_source.py','prepare_diagnostics.py']:
 result=subprocess.run(['python3',script],cwd=HERE)
 if result.returncode:raise SystemExit(result.returncode)
result=subprocess.run(['python3',str(CHECKER/'integration-preparation/current-closure/build_support.py')],cwd=HERE)
if result.returncode:raise SystemExit(result.returncode)
(HERE/'docs/wave-phase.txt').write_text('finished\n')
