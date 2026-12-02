#!/usr/bin/env python3
"""Uncompiled canonical-family backup only; never runs Lean or edits native sources."""
from pathlib import Path
import ast,hashlib,json,re
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
CLOSURE=ROOT/'submission/checker/integration-preparation/current-closure'
sha=lambda b:hashlib.sha256(b).hexdigest()
through_path=CLOSURE/'unverified-through/Through79b.pure-applications.policy-draft.lean'
ref_path=CLOSURE/'refutation-pure/Refutation85c.pure-applications.policy-draft.lean'
through=through_path.read_text();ref=ref_path.read_text()
assert sha(through.encode())=='15c66030ed9dac27dafb6fa74e12b29f698cf250f443d4b1d1804eac5a54de8d'
assert sha(ref.encode())=='8e5210c55277aa13fc947553ba0d06aca3ee8d55c27515e7509885edb9807f5a'
# Keep the exact generic evaluator and public complete empty-word family.
# Drop the theorem that every arbitrary representative has empty word.
first=through[through.index('namespace ThroughStringWitness'):through.index('set_option maxHeartbeats 2000000 in\nprivate theorem native_word_empty')]
first+='end ThroughStringWitness\n'
second_start=through.index('namespace ThroughStringWitness\nopen AffineFrobeniusBrauerPresentation',through.index('private theorem native_word_empty'))
second_stop=through.rfind('set_option maxHeartbeats',0,through.index('private theorem nativeThroughMember'))
second=through[second_start:second_stop]
member_start=second_stop
member_stop=through.index('set_option maxHeartbeats 2000000 in\ntheorem decorated_vertical')
member=through[member_start:member_stop].replace('private theorem nativeThroughMember','private theorem canonicalThroughMember',1)
old='''  ∀ givenRepresentative : (∀ m : Matching, Representative m),
  let result := constructD givenRepresentative
  let representative := result.1
  ∀ (m : Matching)
    (partnerBottom : m.1 0 = 1) (partnerTop : m.1 1 = 0)
    (emptyWord : (representative m).1 = [])
    (bottomEq : bottom m = [0]) (topEq : top m = [0])'''
new='''  let givenRepresentative : (∀ m : Matching, Representative m) :=
    completeThroughStringFamily K A F JPlus JMinus BPlus BMinus
      plusHomogeneous minusHomogeneous
  let result := constructD givenRepresentative
  let representative := result.1
  let m : Matching := throughMatching
  let partnerBottom : m.1 0 = 1 := partner_bottom m
  let partnerTop : m.1 1 = 0 := partner_top m
  let emptyWord : (representative m).1 = [] := rfl
  let bottomEq : bottom m = [0] := bottom_eq m
  let topEq : top m = [0] := top_eq m
  ∀'''
assert member.count(old)==1
member=member.replace(old,new)
eval_start=through.index('set_option maxHeartbeats 2000000 in\ntheorem evaluate_vertical')
eval_stop=through.index('\nend ThroughStringWitness',eval_start)+len('\nend ThroughStringWitness')
evaluate=through[eval_start:eval_stop]
helper='''
namespace ThroughStringWitness

/- One certified canonical family only. Cyclicity discharges vanishing here;
no zero-bubble equation is supplied as an assumption. -/
set_option maxHeartbeats 2000000 in
private theorem canonicalZeroMember
    (K A : Type) [instField : Field K] [instRing : Ring A] [instAlg : Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (purelyEven : F.1 1 = ⊥)
    (JPlus JMinus : Type)
    (positive : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
    (negative : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1)))
    (hPlus : ∀ i : JPlus, ∃ p : ZMod 2, (positive i : A) ∈ F.1 p)
    (hMinus : ∀ i : JMinus, ∃ p : ZMod 2, (negative i : A) ∈ F.1 p)
    (a : A) (iOne iA : JPlus) (oneLabel : (positive iOne : A) = 1)
    (bubbleLabel : (positive iA : A) = a)
    (inSpan : a ∈ Submodule.span K {c : A | ∃ x y : A, c = x * y - y * x}) :
    let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
    let apply := presentation.1
    let zero (b : Nat × Nat) := apply (.inr (.inl (.inl b))) (fun j => Fin.elim0 j)
    let constructD := _root_.DecoratedBrauerMatchingSet K A F JPlus JMinus
      positive negative hPlus hMinus 1 1
    let family := completeThroughStringFamily K A F JPlus JMinus
      positive negative hPlus hMinus
    zero (1, 1) ∈ (constructD family).2.2.1 := by
  intro presentation apply zero constructD family
  have member := @canonicalThroughMember K A instField instRing instAlg F purelyEven
    JPlus JMinus positive negative hPlus hMinus a iOne iA
    (show Even (0 : Nat) from ⟨0, rfl⟩) oneLabel bubbleLabel
  have vanishes := (_root_.CyclicTokenClosure K A F purelyEven 0).2.2 a inSpan
  have evaluation := evaluate_vertical K A F purelyEven a vanishes
  exact (without_expected_type (evaluation.2 ▸ member))

end ThroughStringWitness
'''
core=first+second+member+evaluate+'\n'+helper
# Reuse all concrete algebra/eigenbasis, zero obstruction and full reviewed endpoint
# helpers, replacing only the stronger Through supplier call with the canonical one.
ref=re.sub(r'^import \S+\s*\n','',ref,flags=re.M)
start=ref.index('  -- Theorem 4.1, steps 1–3.')
stop=ref.index('  refine ⟨F, hF, positive, negative, positiveRange, negativeRange, ?_⟩',start)
replacement='''  -- Equation (7) supplies a concrete commutator, and cyclicity proves
  -- its zero-dot bubble zero inside the presented source category.
  have purelyEven : F.1 1 = ⊥ :=
    (congrFun hF.1 (1 : ZMod 2)).trans data.2.2.2.2.2.2.2
  have oneInRange : (1 : A) ∈ Set.range (fun i => (positive i : A)) := by
    rw [positiveRange]
    have basisOne : basis 1 = (1 : A) := rfl
    rw [← basisOne]
    exact Set.mem_insert _ _
  have aInRange : a ∈ Set.range (fun i => (positive i : A)) := by
    rw [positiveRange]
    exact Set.mem_insert_of_mem (basis 1) (Set.mem_insert_of_mem (basis u)
      (Set.mem_insert_of_mem (basis v) (Set.mem_insert a {basis h + basis h⁻¹})))
  let iOne := Classical.choose oneInRange
  have oneLabel := Classical.choose_spec oneInRange
  let iA := Classical.choose aInRange
  have bubbleLabel := Classical.choose_spec aInRange
  let x : A := basis data.1.1 * basis h⁻¹
  let y : A := basis h
  have commutator : a = x * y - y * x :=
    _root_.AllAlgebraAndBasisHypotheses.2.2.2.2.2.2
  have inSpan : a ∈ Submodule.span Complex {c : A | ∃ x y : A, c = x * y - y * x} :=
    Submodule.subset_span (show a ∈ {c : A | ∃ x y : A, c = x * y - y * x}
      from ⟨x, y, commutator⟩)
  have nativeZeroMember := ThroughStringWitness.canonicalZeroMember Complex A F purelyEven
    (Fin 5) (Fin 1) positive negative hPlus hMinus a iOne iA oneLabel bubbleLabel inSpan
'''
ref=ref[:start]+replacement+ref[stop:]
fragment=(HERE.parent/'FinalBridge.fragment.lean').read_text()
support_path=CLOSURE/'drafts/Support.closed.canonical.lean';support=support_path.read_text()
assert sha(support.encode())=='d5a9ecd24839b9268c4de54e02ab11d3247e4848e3ed0ec231699c55339a749c'
prefix=support[:support.index('/- Actual native proof support: DecoratedThroughStringWithZeroBubble;')]
text=prefix+'\n/- UNCOMPILED BACKUP: canonical family only; source preparation has no proof credit. -/\n'+core+'\n'+ref+'\n'+fragment
policy=ROOT/'evidence/submission-policy/lint.py';tree=ast.parse(policy.read_text())
nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='strip_comments' or isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='BANNED' for t in n.targets)]
ns={'re':re,'errors':[]};exec(compile(ast.Module(body=nodes,type_ignores=[]),str(policy),'exec'),ns)
code=ns['strip_comments'](text);errors=list(ns['errors'])
for pat in ns['BANNED']:
 if m:=re.search(pat,code):errors.append('forbidden '+repr(m[0]))
for m in re.finditer(r'\bset_option\s+([\w.]+)\s+(\S+)(\s+in\b)?',code):
 if m[1] not in ('maxHeartbeats','maxRecDepth','synthInstance.maxHeartbeats','synthInstance.maxSize') or not m[2].isdigit() or not m[3]:errors.append('forbidden option '+m[0])
assert not errors,errors
assert 'native_word_empty' not in code and 'assemble_witness' not in code and 'decorated_vertical' not in code
assert not re.search(r'\bDecoratedThroughStringWithZeroBubble\b',code)
assert code.count('OMA.disproof')==1
native_type=json.loads((ROOT/'translations/RefutationOfThePrintedUniversalConjecture.json').read_text())['type']
assert 'theorem RefutationOfThePrintedUniversalConjecture : (\n'+native_type+'\n) :=' in text
core_path=HERE/'CanonicalMember.core.draft.lean';core_path.write_text(core)
ref_out=HERE/'CanonicalRefutation.draft.lean';ref_out.write_text(ref)
full_path=HERE/'Final.one-instance.canonical.draft.lean';full_path.write_text(text)
record={'status':'complete alternative source candidate only; no elaboration/proof credit; main route unchanged','inputs':{str(p.relative_to(ROOT)):sha(p.read_bytes()) for p in [through_path,ref_path,support_path,HERE.parent/'FinalBridge.fragment.lean']},'outputs':{str(p.relative_to(ROOT)):{'sha256':sha(p.read_bytes()),'bytes':p.stat().st_size} for p in [core_path,ref_out,full_path]},'semantic_Through_adapter_terms':4,'original_Through_adapter_terms':8,'retained_Refutation_adapter_terms':2,'new_ordinary_membership_transport':1,'arbitrary_family_word_empty_proof_removed':True,'complete_canonical_family_and_generic_renderer_reused':True,'actual_D_and_checked_public_whole_positive_equality_preserved':True,'full_reviewed_Refutation_type_byte_identical':True,'zero_bubble_assumption_added':False,'final_conditional_assumption_added':False,'static_pattern_scan_pass':True,'kernel_and_recursive_Std3_checked':False,'compiler_jobs_launched':False,'native_sources_state_or_registrations_changed':False,'remaining_gaps':['canonical result representative emptyWord rfl must elaborate under exact4.33 public presentation/D aliases','four existing ordinary renderer/equality/reduction adapters must kernel-check under4.33','new canonicalZeroMember Eq transport must connect same canonical D and operations','modified concrete Refutation helper must kernel-check at exact accepted full endpoint','entire final candidate and OMA target require actual4.33 kernel/Std3 and official checker validation']}
(HERE/'source-receipt.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record['outputs'],indent=2))
