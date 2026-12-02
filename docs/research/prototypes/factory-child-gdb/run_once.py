from pathlib import Path
import hashlib,json,os,subprocess,time
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[3]
if (HERE/'started.json').exists():raise SystemExit('One diagnostic only; no blind retry')
through='DecoratedThroughStringWithZeroBubble';s=json.loads((ROOT/'state.json').read_text())
if s.get('proved',{}).get(through):
 (HERE/'skip.json').write_text(json.dumps({'status':'skipped nativeThrough credited','native_credit':s['proved'][through]},indent=2)+'\n');raise SystemExit(0)
cmd=['systemd-run','--user','--scope','--quiet','--slice=leanworkflow-f8952ffa841e1be6.slice','/usr/bin/time','-v','flock','-w','600','-E','75','/run/user/1000/leanworkflow-f8952ffa841e1be6.compile.lock','timeout','--signal=TERM','--kill-after=5s','180s','python3',str(HERE/'profile_inner.py')]
(HERE/'started.json').write_text(json.dumps({'command':cmd,'purpose':'one childGDB root-cause sample, no proof retry/nativecredit','timeout_after_sharedlock_seconds':180,'wait_lock_seconds':600,'sample_after':'concrete assignment marker, or130s fallback','source_edits':False},indent=2)+'\n');t=time.time()
with (HERE/'outer.log').open('w') as out:r=subprocess.run(cmd,cwd=ROOT,env=os.environ.copy(),stdout=out,stderr=subprocess.STDOUT)
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();record={'scope':'diagnostic only, no native/official/proof credit','exit_code':r.returncode,'command':cmd,'wall_seconds_including_lock_wait':time.time()-t,'outer_log_sha256':sha(HERE/'outer.log')}
if (HERE/'outcome.json').exists():record['inner']=json.loads((HERE/'outcome.json').read_text())
(HERE/'receipt.json').write_text(json.dumps(record,indent=2)+'\n');print((HERE/'outer.log').read_text());print(json.dumps(record,indent=2));raise SystemExit(r.returncode)
