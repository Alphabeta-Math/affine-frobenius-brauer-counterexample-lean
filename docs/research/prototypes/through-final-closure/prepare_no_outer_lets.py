#!/usr/bin/env python3
"""Uncompiled hypothesis only: explicit vanishing binder, immediate named-Phi codomain."""
from pathlib import Path
import hashlib,json,difflib
HERE=Path(__file__).resolve().parent
source=HERE/'GenericWitnessFactoryTail.lean'; text=source.read_text()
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
new='''        (bubbleLabel : (positive iA : A) = a) (evenZero : Even (0 : Nat))
        (vanishes : (_root_.RightTokenClosure K A F purelyEven).1 0 a =
          (_root_.AffineFrobeniusBrauerPresentation K A F).1
            (.inr (.inl (.inl (0, 0)))) (fun j => Fin.elim0 j)),
          witnessStatement K A F degreeZero purelyEven positive negative a := by
    intro K A instField instRing instAlg F degreeZero purelyEven positive negative
      a iOne iA oneLabel bubbleLabel evenZero vanishes
'''
assert text.count(old)==1
variant=text.replace(old,new,1)
# Add only non-delta shape diagnostics, if this hypothesis is subsequently approved for a check.
anchor='''      let expected ← goal.getType
      liftM (IO.eprintln s!"FACTORY_STAGE concrete application'''
replacement='''      let expected ← goal.getType
      let actualZetaOnly ← Lean.Meta.zetaReduce actual (zetaDelta := false)
      let expectedZetaOnly ← Lean.Meta.zetaReduce expected (zetaDelta := false)
      liftM (IO.eprintln s!"FACTORY_SHAPE actual(let={actual.isLet},app={actual.isApp},fvar={actual.isFVar},mvar={actual.isMVar},args={actual.getAppNumArgs}) expected(let={expected.isLet},app={expected.isApp},fvar={expected.isFVar},mvar={expected.isMVar},args={expected.getAppNumArgs}) zetaOnly(actualLet={actualZetaOnly.isLet},actualArgs={actualZetaOnly.getAppNumArgs},expectedLet={expectedZetaOnly.isLet},expectedArgs={expectedZetaOnly.getAppNumArgs},sameHead={actualZetaOnly.getAppFn == expectedZetaOnly.getAppFn})")
      liftM (IO.eprintln s!"FACTORY_STAGE concrete application'''
assert variant.count(anchor)==1
variant=variant.replace(anchor,replacement,1)
out=HERE/'GenericWitnessFactoryNoOuterLets.lean';out.write_text(variant)
(HERE/'no-outer-lets.diff').write_text(''.join(difflib.unified_diff(text.splitlines(True),variant.splitlines(True),fromfile=source.name,tofile=out.name)))
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
record={'status':'UNCOMPILED source hypothesis only; do not apply until leading-let cause is observed',
 'base_source_sha256':sha(source),'variant_source_sha256':sha(out),
 'only_mathematical_telescope_change':'same vanishes premise written directly, removes five definitionally redundant outer lets; named witnessStatement codomain unchanged',
 'generic_factory_intro_change':'remove five let names presentation/apply/zero/Hom/b; all logical/instance parameters retained',
 'diagnostics':'isLet/isApp/isFVar/isMVar/getAppNumArgs and zetaDelta=false shape; no global delta/actualD expansion',
 'compiler_launched':False,'proof_or_axiom_credit':False,'endpoint_statement_changed':False,
 'worker_or_native_state_changed':False}
(HERE/'no-outer-lets-binding.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record,indent=2))
