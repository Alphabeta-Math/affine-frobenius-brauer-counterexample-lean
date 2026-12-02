#!/usr/bin/env python3
"""Executed only after shared lock acquisition; skip if engine has credited Through meanwhile."""
from pathlib import Path
import hashlib,json,os,subprocess,time
HERE=Path(__file__).resolve().parent; ROOT=HERE.parents[3]
state=json.loads((ROOT/'state.json').read_text())
through='DecoratedThroughStringWithZeroBubble'
if state.get('proved',{}).get(through):
 record={'status':'skipped: native Through acquired engine proof credit before prototype launch',
         'native_credit':state['proved'][through],'compiler_launched':False}
 (HERE/'inner-outcome.json').write_text(json.dumps(record,indent=2)+'\n')
 print(json.dumps(record),flush=True);raise SystemExit(0)
source=HERE/'GenericWitnessFactoryTail.lean'
bind=json.loads((HERE/'candidate-binding.json').read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(source)==bind['candidate_sha256']
for name,digest in bind['support_files_sha256'].items():assert sha(ROOT/name)==digest
accepted=json.loads((ROOT/'translations/DecoratedThroughStringWithZeroBubble.json').read_text())['type']
type_source=source.read_text().split('theorem DecoratedThroughStringWithZeroBubble : (',1)[1].split('\n) :=\n',1)[0]
import re
assert re.sub(r'\s+','',accepted)==re.sub(r'\s+','',type_source)
command=['/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean','-j1','-o',str(HERE/'GenericWitnessFactoryTail.olean'),str(source)]
env=os.environ.copy();env['LEAN_PATH']=str(HERE/'inputs')+':'+(ROOT/'docs/research/prototypes/through-renderer/native-lean-path.txt').read_text().strip()
env['LEAN_SYSROOT']='/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2'
(HERE/'acquired.json').write_text(json.dumps({'acquired_epoch':time.time(),'command':command,'compiler_launched':True,'source_sha256':sha(source),'LEAN_PATH':env['LEAN_PATH']},indent=2)+'\n')
print('FACTORY_CHECK shared lock acquired; native Through still uncredited; launching exact candidate',flush=True)
result=subprocess.run(command,cwd=HERE,env=env)
(HERE/'inner-outcome.json').write_text(json.dumps({'status':'Lean returned; wrapper must validate actual AX report','exit_code':result.returncode,'compiler_launched':True},indent=2)+'\n')
raise SystemExit(result.returncode)
