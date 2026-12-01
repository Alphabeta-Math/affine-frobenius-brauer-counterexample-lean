import json
from pathlib import Path

context = json.loads(Path('context.json').read_text())
previous = context['previous']['type']
start = previous.index('let printedConjecture : Prop :=')
end = previous.index('let G := ', start)
concrete = previous[:start] + previous[end:].removesuffix('¬ printedConjecture')
universal = '''(let printedConjecture : Prop :=
   ∀ (K : Type*) (A : Type*) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
     (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type*)
     (positive : _root_.Module.Basis JPlus K (_root_.Module.End.eigenspace F.2.2.1 1))
     (negative : _root_.Module.Basis JMinus K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
     (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (positive i : A) ∈ F.1 p)
     (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (negative i : A) ∈ F.1 p)
     (r s : _root_.Nat),
     let apply := (_root_.AffineFrobeniusBrauerPresentation K A F).1
     let boundary := (r, s)
     let zero := apply (.inr (.inl (.inl boundary))) (fun i => _root_.Fin.elim0 i)
     let Hom := type_of% zero
     let add (x y : Hom) : Hom :=
       apply (.inr (.inl (.inr (.inr (.inl boundary)))))
         (_root_.Fin.cases x (_root_.Fin.cases y (fun i => _root_.Fin.elim0 i)))
     let scale (c : K) (x : Hom) : Hom :=
       apply (.inr (.inl (.inr (.inl (boundary, c)))))
         (_root_.Fin.cases x (fun i => _root_.Fin.elim0 i))
     let D : _root_.Set Hom :=
       (_root_.DecoratedBrauerMatchingSet K A F JPlus JMinus positive negative
         plusHomogeneous minusHomogeneous r s).2.2.1
     ∃ (additive : _root_.AddCommMonoid Hom) (module : @_root_.Module K Hom _ additive),
       (letI := additive; (0 : Hom) = zero ∧ (fun x y : Hom => x + y) = add) ∧
       (letI := additive; letI := module; (fun (c : K) (x : Hom) => c • x) = scale) ∧
       (letI := additive; letI := module;
         _root_.LinearIndepOn K (_root_.id : Hom → Hom) D ∧ _root_.Submodule.span K D = ⊤)
 ¬ printedConjecture)'''

translation = concrete + universal
Path('type.lean.txt').write_text(translation + '\n')

signature = context['translations']['DecoratedBrauerMatchingSet']['type']
signature = signature.replace('(K : Type*) (A : Type*)', '(K : Type uK) (A : Type uA)', 1)
signature = signature.replace('(JPlus JMinus : Type*)', '(JPlus JMinus : Type uJ)', 1)
concrete_check = concrete.replace('_root_.DecoratedBrauerMatchingSet', 'decoratedSmall')
universal_check = universal.replace('_root_.DecoratedBrauerMatchingSet', 'decoratedGeneric')
Path('Check.lean').write_text('''import CheckSignatures
import Mathlib.LinearAlgebra.LinearIndependent.Defs

set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
universe uK uA uJ

abbrev GenericDecoratedSetSignature := (
''' + signature + '''
)

section
variable (decoratedSmall : DecoratedBrauerMatchingSetSignature)
variable (decoratedGeneric : GenericDecoratedSetSignature.{uK, uA, uJ})
def RefutationOfThePrintedUniversalConjecture : Prop :=
''' + concrete_check + universal_check + '''
end

set_option pp.universes true in
#check RefutationOfThePrintedUniversalConjecture
#print axioms RefutationOfThePrintedUniversalConjecture
''')
