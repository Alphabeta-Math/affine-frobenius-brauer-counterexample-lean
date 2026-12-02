#!/usr/bin/env python3
"""Pure-term packaging draft from a frozen UNVERIFIED worker source; never assigns credit."""
from pathlib import Path
import hashlib
import json
import re
HERE=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
src=HERE/'79b700d31bae104f8a40e43c89084bbd7ef9e5c9ef1da43b1abed997251cc805.lean'
text=src.read_text(); assert sha(src.read_bytes())==src.stem
lines=text.splitlines(keepends=True)
blocks=[]
i=0
while i<len(lines):
 m=re.match(r'^(\s*)(?:· )?run_tac do\s*$',lines[i].rstrip('\n'))
 if not m:i+=1;continue
 start=i; indent=len(m.group(1)); bullet=lines[i].lstrip().startswith('· '); i+=1
 while i<len(lines):
  if lines[i].strip() and len(lines[i])-len(lines[i].lstrip())<=indent:break
  i+=1
 blocks.append((start,i,indent,bullet,''.join(lines[start:i])))
assert len(blocks)==8
exprs=[
 'Eq.trans nativeEq calculation',
 'Eq.trans relabeledClosure reverseClosure',
 '@reduce_vertical_composite K A Hom op unitLaws openLabel bubbleValue disjoint',
 'Eq.trans drawn (Eq.trans reduced unitLabel)',
 '@nativeThroughMember K A instField instRing instAlg F purelyEven JPlus JMinus positive negative hPlus hMinus givenRepresentative m partnerBottom partnerTop emptyWord bottomEq topEq a iOne iA evenZero oneLabel bubbleLabel',
 '@decorated_vertical K A instField instRing instAlg F purelyEven JPlus JMinus positive negative hPlus hMinus a iOne iA oneLabel bubbleLabel evenZero givenRepresentative',
 '@evaluate_vertical K A instField instRing instAlg F purelyEven a vanishes',
 '@witnessFactory _root_.Complex A _ _ _ F degreeZero purelyEven positive negative a iOne iA oneLabel bubbleLabel evenZero inSpan',
]
# Last tactic source line includes the closing parenthesis of the whole endpoint value.
assert blocks[-1][4].rstrip().endswith('(Lean.Meta.mkExpectedPropHint proof target))')
out=[]; cursor=0; changes=[]
for (a,b,indent,bullet,old),expr in zip(blocks,exprs):
 out.extend(lines[cursor:a]); prefix=' '*indent+('· ' if bullet else '')
 replacement=prefix+'exact (without_expected_type ('+expr+'))'+(')' if (a,b,indent,bullet,old)==blocks[-1] else '')+'\n'
 out.append(replacement);changes.append({'line':a+1,'old_block_sha256':sha(old.encode()),'replacement':replacement.strip(),'kind':'exact ordinary application of the same kernel term constructor'})
 cursor=b
out.extend(lines[cursor:]); pure=''.join(out)
assert not re.search(r'\brun_tac\b',pure)
# Diagnostic-only imports/options/attribute are retained separately in this core draft.
# Their removal/localization is a later explicit transformation, never blind semantic stripping.
path=HERE/'Through79b.pure-applications.core-draft.lean';path.write_text(pure)
record={'status':'UNVERIFIED ordinary-term replacement draft only; not native/site proof credit',
 'frozen_source_sha256':src.stem,'draft_source_sha256':sha(pure.encode()),'semantic_blocks_replaced':changes,
 'same_explicit_helper_argument_order':True, 'class_prefix_holes_are_to_be_inferred_from_existing_F_type':True,'root_Complex_preserved':True,
 'remaining_packaging_obligations':['genericrenderer alreadyinlined; validate allactualsource under checker pins','current canonicalsource imports no explicitLean helper; verify no leftoverMeta references','localize numeric options and remove diagnostic boolean options/local irreducible attribute with recheck','replay exact accepted Through type and recursive Std3 under4.33; no theorem success from this draft'],
 'axiom_or_stub_added':False,'worker_or_native_state_changed':False,'final_disproof_generated':False}
(HERE/'Through79b.pure-application-draft-receipt.json').write_text(json.dumps(record,indent=2)+'\n')
print('Prepared8 pure application replacements; UNVERIFIED, remaining packaging explicit.')
