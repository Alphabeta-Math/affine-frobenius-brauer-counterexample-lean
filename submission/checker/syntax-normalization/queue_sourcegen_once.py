#!/usr/bin/env python3
"""One root-authorized source-only production wave, not a proof theorem check."""
from pathlib import Path
import hashlib,json,os,subprocess,time
HERE=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
started=HERE/'docs/sourcegen-queued-started.json'
if started.exists():raise SystemExit('BLOCKED: sourcegen one-shot already launched')
tool=HERE/'tool/Normalize.lean';artifact=HERE/'tool/Normalize.olean'
checked=json.loads((HERE/'docs/corrected-tool-queued-receipt.json').read_text())
assert checked['exit_code']==0 and checked['inputs_sha256'][str(tool)]==sha(tool)
assert checked['outputs_sha256'][str(artifact)]==sha(artifact)
command=['systemd-run','--user','--scope','--quiet','--slice=leanworkflow-f8952ffa841e1be6.slice',
 '/usr/bin/time','-v','flock','-w','600','-E','75','/run/user/1000/leanworkflow-f8952ffa841e1be6.compile.lock',
 'timeout','--signal=TERM','--kill-after=5s','120s','python3',str(HERE/'sourcegen_inner.py')]
record={'command':command,'cwd':str(HERE),'tool_source_sha256':sha(tool),'tool_artifact_sha256':sha(artifact),
 'runner_sha256':sha(HERE/'sourcegen_inner.py'),'lock_wait_limit_seconds':600,'check_timeout_after_acquisition':120,
 'authorization':'root immediate sourcegeneration before QuantumD240 if ready; no theorem/AX credit','no_nested_flock':True,
 'native_source_or_state_changed':False}
with started.open('x') as out:out.write(json.dumps(record,indent=2)+'\n')
(HERE/'docs/wave-phase.txt').write_text('sourcegen_queued\n')
t0=time.time()
with (HERE/'logs/sourcegen-queued.log').open('w') as out:
 result=subprocess.run(command,cwd=HERE,env=os.environ.copy(),stdout=out,stderr=subprocess.STDOUT)
record.update(exit_code=result.returncode,total_wall_seconds_including_lock_wait=time.time()-t0,
 last_phase=(HERE/'docs/wave-phase.txt').read_text(),log_sha256=sha(HERE/'logs/sourcegen-queued.log'))
(HERE/'docs/sourcegen-queued-receipt.json').write_text(json.dumps(record,indent=2)+'\n')
print((HERE/'logs/sourcegen-queued.log').read_text());print(json.dumps(record,indent=2));raise SystemExit(result.returncode)
