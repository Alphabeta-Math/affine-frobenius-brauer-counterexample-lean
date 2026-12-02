#!/usr/bin/env python3
"""One root-authorized queued SHORT120 tool/source wave, timeout after acquisition."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import time

HERE=Path(__file__).resolve().parent
started=HERE/'docs/short-wave-started.json'
if started.exists():raise SystemExit('BLOCKED: authorized one-shot short wave already launched; no blind retry')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
command=['systemd-run','--user','--scope','--quiet','--slice=leanworkflow-f8952ffa841e1be6.slice',
 '/usr/bin/time','-v','flock','/run/user/1000/leanworkflow-f8952ffa841e1be6.compile.lock',
 'timeout','--signal=TERM','--kill-after=5s','120s','python3',str(HERE/'wave_inner.py')]
record={'command':command,'cwd':str(HERE),'tool_source_sha256':sha(HERE/'tool/Normalize.lean'),
 'inner_runner_sha256':sha(HERE/'wave_inner.py'),'timeout_seconds_after_shared_lock':120,
 'single_blocking_call_authorization':'root resumed compatibility task: after Quantum primary and Counter stagedCyclic wave',
 'no_nested_flock':True,'native_state_or_sources_changed':False,'scope':'tool and source production only; no theorem/AX credit'}
with started.open('x') as out:out.write(json.dumps(record,indent=2)+'\n')
(HERE/'docs/wave-phase.txt').write_text('queued\n')
start=time.time()
with (HERE/'logs/short-wave.log').open('w') as out:
 result=subprocess.run(command,cwd=HERE,env=os.environ.copy(),stdout=out,stderr=subprocess.STDOUT)
record.update(exit_code=result.returncode,total_wall_seconds_including_lock_wait=time.time()-start,
 last_phase=(HERE/'docs/wave-phase.txt').read_text(),log_sha256=sha(HERE/'logs/short-wave.log'))
(HERE/'docs/short-wave-receipt.json').write_text(json.dumps(record,indent=2)+'\n')
print((HERE/'logs/short-wave.log').read_text())
print(json.dumps(record,indent=2))
raise SystemExit(result.returncode)
