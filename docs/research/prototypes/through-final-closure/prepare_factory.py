#!/usr/bin/env python3
"""Freeze a faithful generic-witness-factory tail candidate, no compile or worker writes."""
from pathlib import Path
import hashlib,json,re,shutil
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
ARCH=ROOT/'evidence/agent-work/proof-main-cb1b637d-6657-4952-9727-4e8c2ca383b3'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
exact=ARCH/'ExactInstanceTail.lean';detail=ARCH/'FinalTailDetail.lean'
for name in ['ExactInstanceTail.lean','DirectTail.lean','FinalTailDetail.lean','WitnessPrefix.lean','WitnessPrefix.olean','WitnessPrefix.log']:
 p=ARCH/name; q=HERE/'inputs'/name
 if q.exists():assert q.read_bytes()==p.read_bytes()
 else:shutil.copyfile(p,q)
generic=ROOT/'docs/research/prototypes/through-renderer'
for name in ['GenericRendererOnly.lean','GenericRendererOnly.olean','generic-checked-receipt.json']:
 p=generic/name;q=HERE/'inputs'/name
 if q.exists():assert q.read_bytes()==p.read_bytes()
 else:shutil.copyfile(p,q)
# Preserve original generic assembly proof, including semantic Meta applications.
head=detail.read_text().split('theorem DecoratedThroughStringWithZeroBubble : (',1)[0]
assert head.count('private theorem assemble_witness')==1
public=exact.read_text().split('theorem DecoratedThroughStringWithZeroBubble : (',1)[1]
typ,body=public.split('\n) :=\n',1)
# Extract same imported-helper geometry/zero argument telescope, but name the local public statement explicitly.
factory='''  have witnessFactory :
      ∀ (K A : Type) [Field K] [Ring A] [Algebra K A]
        (F : _root_.SymmetricInvolutiveFrobeniusData K A)
        (degreeZero : F.1 0 = ⊤) (purelyEven : F.1 1 = ⊥)
        (positive : Module.Basis (Fin 5) K (Module.End.eigenspace F.2.2.1 1))
        (negative : Module.Basis (Fin 1) K (Module.End.eigenspace F.2.2.1 (-1)))
        (a : A) (iOne iA : Fin 5) (oneLabel : (positive iOne : A) = 1)
        (bubbleLabel : (positive iA : A) = a) (evenZero : Even (0 : Nat)),
        let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
        let apply := presentation.1
        let zero (boundary : Nat × Nat) := apply (.inr (.inl (.inl boundary))) (fun j => Fin.elim0 j)
        let Hom : Nat × Nat → Type := fun boundary => type_of% (zero boundary)
        let b : Hom (0, 0) := (_root_.RightTokenClosure K A F purelyEven).1 0 a
        b = zero (0, 0) →
          witnessStatement K A F degreeZero purelyEven positive negative a := by
    intro K A instField instRing instAlg F degreeZero purelyEven positive negative
      a iOne iA oneLabel bubbleLabel evenZero presentation apply zero Hom b vanishes
    exact (without_expected_type
      (@ThroughStringWitness.assemble_witness K A instField instRing instAlg F
        degreeZero purelyEven positive negative a iOne iA oneLabel bubbleLabel evenZero vanishes))
  run_tac liftM (IO.eprintln "FACTORY_STAGE generic named-statement factory checked")
'''
intro='''  intro representativeFamilyType witnessStatement G A data basis u v h a trace star grading
    F hF positive negative positiveRange negativeRange degreeZero purelyEven
'''
assert body.count(intro)==1
body=body.replace(intro,'''  intro representativeFamilyType witnessStatement
  run_tac liftM (IO.eprintln "FACTORY_STAGE before generic named-statement factory")
'''+factory+'''  intro G A data basis u v h a trace star grading
    F hF positive negative positiveRange negativeRange degreeZero purelyEven
''',1)
# Keep original C[S3] labels, full bases, basis transport, actual zero supplier and instances from F.type.
cut=body.index('  let JPlus := Fin 5\n')
body=body[:cut]+'''  run_tac do
    let arguments ← #[`F, `degreeZero, `purelyEven, `positive, `negative,
      `a, `iOne, `iA, `oneLabel, `bubbleLabel, `evenZero, `vanishes].mapM
      (fun name => Lean.mkFVar <$> Lean.Elab.Tactic.getFVarId (Lean.mkIdent name))
    let factory ← Lean.Elab.Tactic.getFVarId (Lean.mkIdent `witnessFactory)
    Lean.Elab.Tactic.withMainContext do
      let dataType := (← Lean.Meta.inferType arguments[0]!).consumeMData
      unless dataType.isAppOfArity ``SymmetricInvolutiveFrobeniusData 5 do
        throwError "expected Frobenius data with its exact five given arguments"
      let proof := Lean.mkAppN (Lean.mkFVar factory) (dataType.getAppArgs ++ arguments)
      let goal ← Lean.Elab.Tactic.getMainGoal
      let actual ← Lean.Meta.inferType proof
      let expected ← goal.getType
      liftM (IO.eprintln s!"FACTORY_STAGE concrete application ({actual.approxDepth}, {expected.approxDepth}) expected_fvar={expected.isFVar} expected_mvar={expected.isMVar} same_head={actual.getAppFn == expected.getAppFn}")
      Lean.Elab.Tactic.closeMainGoal `concreteNamedWitness proof
  run_tac liftM (IO.eprintln "FACTORY_STAGE concrete goal assigned"))

#print axioms DecoratedThroughStringWithZeroBubble
'''
text=head+'theorem DecoratedThroughStringWithZeroBubble : ('+typ+'\n) :=\n'+body
accepted=ROOT/'translations/DecoratedThroughStringWithZeroBubble.json'
normalized=lambda x:re.sub(r'\s+','',x)
assert normalized(typ)==normalized(json.loads(accepted.read_text())['type'])
path=HERE/'GenericWitnessFactoryTail.lean';path.write_text(text)
# All sources remain source-only until an actual successful compile and Std3 audit.
bindings={str(p.relative_to(ROOT)):sha(p) for p in sorted((HERE/'inputs').iterdir()) if p.is_file()}
record={'status':'UNCOMPILED source-only generic factory candidate; no native credit',
 'candidate_path':str(path.relative_to(ROOT)),'candidate_sha256':sha(path),
 'public_endpoint_type_whitespace_identical':True,'accepted_translation_sha256':sha(accepted),
 'generic_factory_returns_same_local_witnessStatement_head':True,
 'factory_proved_before_concrete_C_S3_lets_introduced':True,
 'actual_zero_supplier_preserved':'AdmissibleUndottedBubbleVanishes F hF with transported complete bases',
 'exact_instance_args':'extract K,A,Field,Ring,Algebra from F.type; no new inferred diamond',
 'checked_prefix_input_axioms':['propext','Classical.choice','Quot.sound'],
 'support_files_sha256':bindings,
 'lean':'leanprover/lean4:v4.36.0-rc2','mathlib':'65d730f7150f21fdfa32f3e73a3f549c1f96a0e9',
 'worker_or_native_state_changed':False,'axiom_or_stub_added':False,'site_pure_code_claimed':False,
 'launch_policy':'send root candidate first; only root may authorize600 after sharedlock after QuantumD240'}
(HERE/'candidate-binding.json').write_text(json.dumps(record,indent=2)+'\n')
print('Prepared faithful generic witnessFactory candidate:',sha(path))
