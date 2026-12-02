from pathlib import Path
import hashlib,json,os,subprocess,time,signal
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[3]
state=json.loads((ROOT/'state.json').read_text());through='DecoratedThroughStringWithZeroBubble'
if state.get('proved',{}).get(through):
 (HERE/'outcome.json').write_text(json.dumps({'status':'skipped native Through already credited','compiler_launched':False,'native_credit':state['proved'][through]},indent=2)+'\n');raise SystemExit(0)
factory=ROOT/'docs/research/prototypes/through-final-closure';source=factory/'GenericWitnessFactoryTail.lean';binding=json.loads((factory/'candidate-binding.json').read_text());sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();assert sha(source)==binding['candidate_sha256']
for name,digest in binding['support_files_sha256'].items():assert sha(ROOT/name)==digest
libroot=ROOT/'.lake/diagnostics/gdb/root/usr/lib/x86_64-linux-gnu';gdb=ROOT/'.lake/diagnostics/gdb/root/usr/bin/gdb'
env=os.environ.copy();env['LEAN_PATH']=str(factory/'inputs')+':'+(ROOT/'docs/research/prototypes/through-renderer/native-lean-path.txt').read_text().strip();env['LEAN_SYSROOT']='/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2';env['LD_LIBRARY_PATH']=str(libroot)+(':'+env['LD_LIBRARY_PATH'] if env.get('LD_LIBRARY_PATH') else '')
cmd=[str(gdb),'-q','-nx','--batch','-x',str(HERE/'sample.gdb'),'--args',env['LEAN_SYSROOT']+'/bin/lean','-j1','-o',str(HERE/'diagnostic-only.olean'),str(source)]
(HERE/'acquired.json').write_text(json.dumps({'acquired_epoch':time.time(),'command':cmd,'source_sha256':sha(source),'gdb_script_sha256':sha(HERE/'sample.gdb'),'compiler_launched':True,'proof_credit':False,'LEAN_PATH':env['LEAN_PATH']},indent=2)+'\n')
try:
 with (HERE/'gdb.log').open('w') as out:r=subprocess.run(cmd,cwd=factory,env=env,stdout=out,stderr=subprocess.STDOUT)
finally:
 # Extra safety only for this own diagnostic inferior, never another worker.
 pidfile=HERE/'inferior-pid.txt'
 if pidfile.exists():
  pid=int(pidfile.read_text());proc=Path('/proc')/str(pid)
  try:
   args=proc.joinpath('cmdline').read_bytes().split(b'\0')
   if str(source).encode() in args and any(x.endswith(b'/bin/lean') for x in args):os.kill(pid,signal.SIGKILL)
  except (FileNotFoundError,ProcessLookupError):pass
(HERE/'outcome.json').write_text(json.dumps({'status':'diagnostic child sampled/terminated or debugger returned; NO proof credit','gdb_exit_code':r.returncode,'compiler_launched':True,'gdb_log_sha256':sha(HERE/'gdb.log'),'source_sha256':sha(source),'child_source_unchanged':sha(source)==binding['candidate_sha256'],'proof_credit':False},indent=2)+'\n')
raise SystemExit(r.returncode)
