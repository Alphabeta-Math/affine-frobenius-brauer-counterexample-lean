#!/usr/bin/env python3
"""Source-only change: factory consumes the exact accepted generic vanishing predicate."""
from pathlib import Path
import hashlib,json,difflib,re
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[3]
base=HERE/'GenericWitnessFactoryTail.lean';text=base.read_text()
old='''        (bubbleLabel : (positive iA : A) = a) (evenZero : Even (0 : Nat)),
        let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
        let apply := presentation.1
        let zero (boundary : Nat × Nat) := apply (.inr (.inl (.inl boundary))) (fun j => Fin.elim0 j)
        let Hom : Nat × Nat → Type := fun boundary => type_of% (zero boundary)
        let b : Hom (0, 0) := (_root_.RightTokenClosure K A F purelyEven).1 0 a
        b = zero (0, 0) →
          witnessStatement K A F degreeZero purelyEven positive negative a := by
    intro K A instField instRing instAlg F degreeZero purelyEven positive negative
      a iOne iA oneLabel bubbleLabel evenZero presentation apply zero Hom b vanishes
'''
predicate='''let β := (_root_.RightTokenClosure K A F purelyEven).1
let apply := (_root_.AffineFrobeniusBrauerPresentation K A F).1
let zero := apply (.inr (.inl (.inl (0, 0)))) (fun j => Fin.elim0 j)
β 0 a = zero'''
new='''        (bubbleLabel : (positive iA : A) = a) (evenZero : Even (0 : Nat)),
        (let β := (_root_.RightTokenClosure K A F purelyEven).1
         let apply := (_root_.AffineFrobeniusBrauerPresentation K A F).1
         let zero := apply (.inr (.inl (.inl (0, 0)))) (fun j => Fin.elim0 j)
         β 0 a = zero) →
          witnessStatement K A F degreeZero purelyEven positive negative a := by
    intro K A instField instRing instAlg F degreeZero purelyEven positive negative
      a iOne iA oneLabel bubbleLabel evenZero vanishes
'''
assert text.count(old)==1
out=text.replace(old,new,1)
accepted=json.loads((ROOT/'translations/AdmissibleUndottedBubbleVanishes.json').read_text())['type']
accepted_pred=accepted.split(': Prop :=\n',1)[1].split('\nlet G :=',1)[0]
norm=lambda s:re.sub(r'\s+','',s)
assert norm(predicate)==norm(accepted_pred)
path=HERE/'GenericWitnessFactoryExactVanishing.lean';path.write_text(out)
(HERE/'exact-vanishing.diff').write_text(''.join(difflib.unified_diff(text.splitlines(True),out.splitlines(True),fromfile=base.name,tofile=path.name)))
# The rejected leading-Phi theory is kept as history, not quietly repurposed as evidence.
lead=HERE/'no-outer-lets-binding.json'
lead_status={'status':'DISMISSED leading-Phi explanation: actual/native probe has same predicate head and all11 arguments structurallyequal',
             'old_variant_binding_sha256':hashlib.sha256(lead.read_bytes()).hexdigest() if lead.exists() else None,
             'independent_new_carrier_hypothesis':'direct Eq infers carrier from R; must be evaluated separately if authorized',
             'compiler_launched':False}
(HERE/'leading-wrapper-hypothesis-disposition.json').write_text(json.dumps(lead_status,indent=2)+'\n')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
record={'status':'UNCOMPILED exact-domain/carrier-inference candidate, no proof/performance credit',
 'base_source_sha256':sha(base),'candidate_source_sha256':sha(path),
 'accepted_Admissible_type_sha256':hashlib.sha256(accepted.encode()).hexdigest(),
 'factory_premise_body_whitespace_equal_to_accepted_generic_bubbleVanishes_body':True,
 'avoids_forcing_Hom_zero_carrier_in_the_concrete_factory_domain':True,
 'mathematical_hypotheses_and_public_endpoint_type_unchanged':True,
 'all_generic_assembly_and_actual_Admissible_supplier_proof_code_retained':True,
 'native_probe_note':'InspectGoal already mirrors this predicate and progressed through allargument checks/targetconversion; this is distinct from owned28210b55 but not new native success',
 'compiler_launched':False,'axiom_or_stub_added':False,'worker_or_native_state_changed':False}
(HERE/'exact-vanishing-binding.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record,indent=2))
