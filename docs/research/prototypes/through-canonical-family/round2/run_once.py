#!/usr/bin/env python3
"""ONE root-authorized focused native120 check, timeout after shared-lock acquisition."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
receipt = HERE/'check-receipt.json'
if receipt.exists() or (HERE/'started.json').exists():
    raise SystemExit('BLOCKED: the authorized single focused check already has a receipt; no blind retry')
source = HERE/'EndpointCanonicalDiagnostic.lean'
command=['systemd-run','--user','--scope','--quiet','--slice=leanworkflow-f8952ffa841e1be6.slice',
         '/usr/bin/time','-v','flock','/run/user/1000/leanworkflow-f8952ffa841e1be6.compile.lock',
         'timeout','--signal=TERM','--kill-after=5s','120s',
         '/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean','-j1',str(source)]
env=os.environ.copy()
env['LEAN_PATH']=(HERE/'native-lean-path.txt').read_text().strip()
env['LEAN_SYSROOT']='/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2'
(HERE/'command.json').write_text(json.dumps(command,indent=2)+'\n')
(HERE/'phase.txt').write_text('not_started\n')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
input_hashes={p.name:sha(p) for p in [source,HERE/'EndpointCanonical.lean',HERE/'EndpointClearR.baseline.lean',HERE/'source-binding.json',HERE/'native-lean-path.txt']}
start=time.time()
with (HERE/'started.json').open('x') as stream:
    json.dump({'started_epoch':start,'source_inputs_sha256':input_hashes,'command':command},stream,indent=2)
    stream.write('\n')
with (HERE/'check.log').open('w') as stream:
    result=subprocess.run(command,cwd=HERE,env=env,stdout=stream,stderr=subprocess.STDOUT)
log=(HERE/'check.log').read_text()
pattern=r"['`]?DecoratedThroughStringWithZeroBubble['`]? depends on axioms: \[(.*?)\]"
match=re.search(pattern,log,re.S)
axioms=[] if not match else [x.strip() for x in match.group(1).split(',') if x.strip()]
ax_pass=match is not None and set(axioms)<= {'propext','Classical.choice','Quot.sound'}
phase=(HERE/'phase.txt').read_text()
record={'scope':'focused whole-Through canonical representative-family prototype only; no native proof credit or site acceptance',
 'status':'full source kernel and recursive std3 audit PASS' if result.returncode==0 and ax_pass else 'not completed/failed; no proof success claimed',
 'command':command,'cwd':str(HERE),'LEAN_PATH':env['LEAN_PATH'],'source_inputs_sha256':input_hashes,
 'blocking_authorization':'root primary two-sided canonical equality repair; one native120 after current Counter/Brauer wave',
 'timeout_seconds_after_shared_lock_acquisition':120,'shared_slice':'leanworkflow-f8952ffa841e1be6.slice (6GiB)',
 'exit_code':result.returncode,'total_wall_seconds_including_lock_wait':time.time()-start,
 'last_phase':phase,'recursive_axioms':axioms,'recursive_std3_audit_pass':ax_pass,
 'log_sha256':sha(HERE/'check.log'),'source_binding_sha256':sha(HERE/'source-binding.json'),
 'worker_or_native_state_changed':False,'site_meta_removal_claimed':False}
receipt.write_text(json.dumps(record,indent=2)+'\n')
print(log)
print(json.dumps(record,indent=2))
raise SystemExit(result.returncode or (0 if ax_pass else 1))
