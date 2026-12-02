from pathlib import Path
import json,hashlib,subprocess,time,sys,os
root=Path(__file__).resolve().parent
project=root.parents[3]
target=sys.argv[1] if len(sys.argv)>1 else 'GenericThroughRenderer'
source=root/(target+'.lean')
blocking='--blocking' in sys.argv
no_export='--no-export' in sys.argv
number=2
while (root/(target+f'-attempt-{number}.json')).exists(): number+=1
log=root/(target+f'-attempt-{number}.log')
command=['systemd-run','--user','--scope','--quiet','--slice=leanworkflow-f8952ffa841e1be6.slice','/usr/bin/time','-v','flock',* ([] if blocking else ['-n','-E','75']),'/run/user/1000/leanworkflow-f8952ffa841e1be6.compile.lock','timeout','--signal=TERM','--kill-after=5s','120s','/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean','-j1',* ([] if no_export else ['-o',str(root/(target+'.olean'))]),str(source)]
(root/(target+f'-attempt-{number}.source.lean')).write_bytes(source.read_bytes())
start=time.time()
env=os.environ.copy();env['LEAN_PATH']=str(root)+':'+(root/'native-lean-path.txt').read_text().strip();env['LEAN_SYSROOT']='/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2'
with log.open('w') as out: result=subprocess.run(command,cwd=project,env=env,stdout=out,stderr=subprocess.STDOUT)
record={'command':command,'cwd':str(project),'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'exit_code':result.returncode,'wall_seconds':time.time()-start,'log':str(log),'no_Lean_if_exit75':result.returncode==75,'blocking_authorization':blocking,'no_export_diagnostic':no_export}
(root/(target+f'-attempt-{number}.json')).write_text(json.dumps(record,indent=2)+'\n')
print(log.read_text());print(json.dumps(record));sys.exit(result.returncode)
