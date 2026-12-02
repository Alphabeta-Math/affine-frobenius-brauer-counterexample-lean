#!/usr/bin/env python3
"""Root-authorized corrected tool check: one queued lock-wait600/check120 call."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import time
HERE=Path(__file__).resolve().parent
CHECKER=HERE.parent
started=HERE/'docs/corrected-tool-queued-started.json'
if started.exists():raise SystemExit('BLOCKED: this one corrected queued tool check was already launched')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=HERE/'tool/Normalize.lean'
number=1
while (HERE/f'logs/tool-{number}.json').exists():number+=1
log=HERE/f'logs/tool-{number}.log'
command=['systemd-run','--user','--scope','--quiet','--slice=leanworkflow-f8952ffa841e1be6.slice',
 '/usr/bin/time','-v','flock','-w','600','-E','75','/run/user/1000/leanworkflow-f8952ffa841e1be6.compile.lock',
 'timeout','--signal=TERM','--kill-after=5s','120s',
 '/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean','-j1',
 '-o','tool/Normalize.olean','tool/Normalize.lean']
env=os.environ.copy();env['LEAN_PATH']=str(HERE)+':'+(CHECKER/'algebra-port/docs/provenance/lean-path.txt').read_text().strip()
env['LEAN_SYSROOT']='/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.33.1'
record={'target':'tool','command':command,'cwd':str(HERE),'LEAN_PATH':env['LEAN_PATH'],
 'inputs_sha256':{str(source):sha(source)},'lock_wait_limit_seconds':600,'check_timeout_seconds_after_acquisition':120,
 'authorization':'root02:01UTC: one corrected blocking syntax-tool check after current native compiler release',
 'no_nested_flock_or_lake':True,'scope':'development-only syntax tool; no source theorem/AX/nativecredit'}
with started.open('x') as out:out.write(json.dumps(record,indent=2)+'\n')
(HERE/'history/corrected-tool-queued-source.lean').write_bytes(source.read_bytes())
t0=time.time()
with log.open('w') as out:result=subprocess.run(command,cwd=HERE,env=env,stdout=out,stderr=subprocess.STDOUT)
artifact=HERE/'tool/Normalize.olean'
record.update(exit_code=result.returncode,total_wall_seconds_including_lock_wait=time.time()-t0,
 outputs_sha256={str(artifact):sha(artifact)} if result.returncode==0 and artifact.exists() else {},
 log=str(log.relative_to(HERE)),log_sha256=sha(log),no_compiler_launched_when_busy=result.returncode==75)
(HERE/f'logs/tool-{number}.json').write_text(json.dumps(record,indent=2)+'\n')
(HERE/'docs/corrected-tool-queued-receipt.json').write_text(json.dumps(record,indent=2)+'\n')
print(log.read_text());print(json.dumps(record,indent=2));raise SystemExit(result.returncode)
