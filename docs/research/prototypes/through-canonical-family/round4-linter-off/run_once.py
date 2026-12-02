from pathlib import Path
import hashlib,json,os,subprocess,time,re
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[4]
BASE=HERE.parent/'round2'
source=BASE/'EndpointCanonicalDiagnostic.lean'
if (HERE/'started.json').exists():raise SystemExit('Preserve one authorized CLI diagnostic; no blind retry')
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
command=['systemd-run','--user','--scope','--quiet','--slice=leanworkflow-f8952ffa841e1be6.slice','/usr/bin/time','-v','flock','/run/user/1000/leanworkflow-f8952ffa841e1be6.compile.lock','timeout','--signal=TERM','--kill-after=5s','120s','/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean','-Dlinter.tacticAnalysis=false','-j1',str(source)]
env=os.environ.copy();env['LEAN_PATH']=(BASE/'native-lean-path.txt').read_text().strip();env['LEAN_SYSROOT']='/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2'
original_phase=(BASE/'phase.txt').read_bytes()
start=time.time()
(HERE/'started.json').write_text(json.dumps({'command':command,'source_sha256':sha(source),'baseline_receipt_sha256':sha(BASE/'check-receipt.json'),'original_phase_sha256':hashlib.sha256(original_phase).hexdigest()},indent=2)+'\n')
try:
 with (HERE/'check.log').open('w') as out:result=subprocess.run(command,cwd=BASE,env=env,stdout=out,stderr=subprocess.STDOUT)
 phase=(BASE/'phase.txt').read_text()
 (HERE/'phase.txt').write_text(phase)
finally:
 (BASE/'phase.txt').write_bytes(original_phase)
log=(HERE/'check.log').read_text();m=re.search(r"DecoratedThroughStringWithZeroBubble['`]? depends on axioms: \[(.*?)\]",log,re.S);ax=[] if not m else[x.strip() for x in m[1].split(',') if x.strip()];ok=result.returncode==0 and m is not None and set(ax)<={'propext','Classical.choice','Quot.sound'}
r={'scope':'CLI-only native performance diagnostic; no native or official proof credit','exit_code':result.returncode,'command':command,'cwd':str(BASE),'source_sha256':sha(source),'source_identical_to_default_on_snapshot':source.read_bytes()==(HERE/'default-on-EndpointCanonicalDiagnostic.lean').read_bytes(),'sole_Lean_option_change':'-Dlinter.tacticAnalysis=false','wall_seconds_including_lock_wait':time.time()-start,'last_phase':phase,'recursive_axioms':ax,'full_source_and_std3_pass':ok,'log_sha256':sha(HERE/'check.log'),'original_phase_restored':(BASE/'phase.txt').read_bytes()==original_phase,'native_state_worker_edits':False}
(HERE/'check-receipt.json').write_text(json.dumps(r,indent=2)+'\n');print(log);print(json.dumps(r,indent=2));raise SystemExit(result.returncode or (0 if ok else 1))
