#!/usr/bin/env python3
"""One source-preserving R-opacity experiment; no worker/state writes."""
from pathlib import Path
import difflib
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
worker = Path('/tmp/lean-agent-qU5uGm/Endpoint.lean')
raw = worker.read_bytes()
text = raw.decode()
sha = lambda b: hashlib.sha256(b).hexdigest()
(HERE/'Endpoint.original.lean').write_bytes(raw)
anchor = '  intro presentation apply Hom R b tokenOne tensorOnUnit f isMember constructD givenRepresentative D\n'
assert text.count(anchor) == 1
patched = text.replace(anchor, anchor+'  -- Prototype hypothesis: keep certified closure data symbolic in this lemma only.\n  clear_value R\n',1)
# Strong same-statement connection: compare exact full public type to accepted translation.
marker = 'theorem DecoratedThroughStringWithZeroBubble : (\n'
assert patched.count(marker)==1
typ = patched.split(marker,1)[1].split('\n) :=\n',1)[0]
accepted_path = ROOT/'translations/DecoratedThroughStringWithZeroBubble.json'
accepted = json.loads(accepted_path.read_text())['type']
normalize = lambda s: re.sub(r'\s+', '', s)
assert normalize(typ) == normalize(accepted), 'Current Endpoint type differs from accepted Through translation'
(HERE/'EndpointClearR.lean').write_text(patched)
(HERE/'source.diff').write_text(''.join(difflib.unified_diff(text.splitlines(True),patched.splitlines(True),fromfile='Endpoint.original.lean',tofile='EndpointClearR.lean')))
# Explicitly pure filesystem diagnostics; keep both semantic run_tac proof constructors.
def mark(tag):
    return f'  run_tac liftM (IO.FS.writeFile "{HERE}/phase.txt" "{tag}")\n'
diag = patched
# A command marker after imports distinguishes file startup from proof-local stages.
first = diag.index('set_option maxHeartbeats')
diag = diag[:first] + f'run_cmd IO.FS.writeFile "{HERE}/phase.txt" "after_imports"\n\n' + diag[first:]
diag = diag.replace(anchor,anchor+mark('before_clear_R'),1)
diag = diag.replace('  clear_value R\n','  clear_value R\n'+mark('after_clear_R'),1)
needle='  have rightClosure : closure = R.1 0 a :=\n'
assert diag.count(needle)==1
diag=diag.replace(needle,mark('before_rightClosure')+needle,1)
needle='  let relations := R.2\n'
assert diag.count(needle)==1
diag=diag.replace(needle,mark('after_rightClosure')+needle,1)
needle='private theorem evaluate_vertical\n'
diag=diag.replace(needle,f'run_cmd IO.FS.writeFile "{HERE}/phase.txt" "decorated_vertical_finished"\n\n'+needle,1)
diag += f'\nrun_cmd IO.FS.writeFile "{HERE}/phase.txt" "full_endpoint_AX_finished"\n'
(HERE/'EndpointClearRDiagnostic.lean').write_text(diag)
# Native imports/pins are reused read-only from the already bound native renderer harness.
pathsrc=ROOT/'docs/research/prototypes/through-renderer/native-lean-path.txt'
(HERE/'native-lean-path.txt').write_bytes(pathsrc.read_bytes())
record={'status':'hypothesis only: not compiled; no native proof credit',
 'worker_source_path':str(worker),'worker_source_sha256':sha(raw),
 'clean_candidate_sha256':sha(patched.encode()),'diagnostic_candidate_sha256':sha(diag.encode()),
 'accepted_translation_path':str(accepted_path.relative_to(ROOT)),
 'accepted_translation_sha256':sha(accepted_path.read_bytes()),
 'accepted_type_whitespace_equal':True,'clear_value_R_count':patched.count('  clear_value R\n'),
 'clear_value_scope':'decorated_vertical only; evaluate_vertical and fixed vanishing supplier unchanged',
 'semantic_meta_proof_blocks_preserved': patched.count('  run_tac do')==text.count('  run_tac do')==2,
 'semantic_change':'none intended; closure data retains its full certified subtype, with value hidden only during this proof',
 'native_import_path_sha256':sha(pathsrc.read_bytes()),
 'lean':'leanprover/lean4:v4.36.0-rc2','mathlib':'65d730f7150f21fdfa32f3e73a3f549c1f96a0e9',
 'worker_or_native_state_changed':False,'site_compatibility_claimed':False}
(HERE/'source-binding.json').write_text(json.dumps(record,indent=2)+'\n')
print('Prepared exact whole-Endpoint clear_value R hypothesis; accepted type preserved.')
