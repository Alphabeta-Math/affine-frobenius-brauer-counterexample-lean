#!/usr/bin/env python3
"""One root-authorized faithful factory600 export+AX after QuantumD; no worker/state writes."""
from pathlib import Path
import hashlib,json,os,re,subprocess,time
HERE=Path(__file__).resolve().parent; ROOT=HERE.parents[3]
started=HERE/'started.json'
if started.exists():raise SystemExit('BLOCKED: authorized one-shot factory check already launched')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
bind=json.loads((HERE/'candidate-binding.json').read_text())
source=HERE/'GenericWitnessFactoryTail.lean';assert sha(source)==bind['candidate_sha256']
state=json.loads((ROOT/'state.json').read_text())
through='DecoratedThroughStringWithZeroBubble'
if state.get('proved',{}).get(through):
 (HERE/'skip-native-through-credited.json').write_text(json.dumps({'status':'skip redundant prototype; native Through credited','source_credit':state['proved'][through]},indent=2)+'\n')
 raise SystemExit('SKIP: native Through is now credited; port the actual verified source')
command=['systemd-run','--user','--scope','--quiet','--slice=leanworkflow-f8952ffa841e1be6.slice',
 '/usr/bin/time','-v','flock','-w','600','-E','75','/run/user/1000/leanworkflow-f8952ffa841e1be6.compile.lock',
 'timeout','--signal=TERM','--kill-after=10s','600s','python3',str(HERE/'factory_check_inner.py')]
record={'status':'queued root-owned candidate, no native proof credit','command':command,'cwd':str(HERE),
 'candidate_sha256':sha(source),'candidate_binding_sha256':sha(HERE/'candidate-binding.json'),
 'inner_runner_sha256':sha(HERE/'factory_check_inner.py'),
 'authorization':'root one actual600 source/export+AX AFTER QuantumD240 actualrelease; waitlock<=600, timeout afteracquire',
 'lock_wait_limit_seconds':600,'check_seconds_after_acquisition':600,
 'recheck_engine_credit_after_acquisition':True,'worker_or_native_state_changed':False}
with started.open('x') as stream:stream.write(json.dumps(record,indent=2)+'\n')
t0=time.time()
logpath=HERE/'logs/factory-check.log'
with logpath.open('w') as out:result=subprocess.run(command,cwd=HERE,env=os.environ.copy(),stdout=out,stderr=subprocess.STDOUT)
log=logpath.read_text()
match=re.search(r"['`]?DecoratedThroughStringWithZeroBubble['`]? depends on axioms: \[(.*?)\]",log,re.S)
axioms=[] if not match else [a.strip() for a in match.group(1).split(',') if a.strip()]
ax_pass=match is not None and set(axioms)<={'propext','Classical.choice','Quot.sound'}
artifact=HERE/'GenericWitnessFactoryTail.olean'
skipped=False
if (HERE/'inner-outcome.json').exists():
 inner=json.loads((HERE/'inner-outcome.json').read_text());skipped=inner.get('compiler_launched') is False
record.update(exit_code=result.returncode,total_wall_seconds_including_lock_wait=time.time()-t0,
 recursive_axioms=axioms,recursive_std3_audit_pass=ax_pass,
 exported_artifact_sha256=sha(artifact) if result.returncode==0 and ax_pass and artifact.exists() else None,
 skipped_due_to_native_credit=skipped,log_sha256=sha(logpath),
 status='SKIP: native Through already credited; no compiler started' if skipped else ('exact full public Through type, kernel export and recursiveStd3 PASS' if result.returncode==0 and ax_pass and artifact.exists() else 'not completed/failed; no native proof success claimed'))
(HERE/'check-receipt.json').write_text(json.dumps(record,indent=2)+'\n')
print(log);print(json.dumps(record,indent=2));raise SystemExit(result.returncode or (0 if ax_pass or skipped else 1))
