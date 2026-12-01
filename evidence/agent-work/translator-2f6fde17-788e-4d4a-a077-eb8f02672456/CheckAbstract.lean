import CheckSignatures

set_option maxHeartbeats 600000
set_option linter.unusedVariables false

section
variable (rightTokenClosure : RightTokenClosureSignature)
variable (decoratedBrauerMatchingSet : DecoratedBrauerMatchingSetSignature)
local notation "_root_.RightTokenClosure" => rightTokenClosure
local notation "_root_.DecoratedBrauerMatchingSet" => decoratedBrauerMatchingSet

#eval IO.eprintln "Signatures imported"

def DecoratedThroughStringWithZeroBubble : Prop :=
let witnessStatement (K A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (degreeZero : F.1 0 = ⊤) (purelyEven : F.1 1 = ⊥)
    (positive : _root_.Module.Basis (_root_.Fin 5) K (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis (_root_.Fin 1) K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
    (a : A) : Prop :=
  let allEven (z : A) : z ∈ F.1 0 :=
    _root_.Eq.mpr (_root_.congrArg (fun S : _root_.Submodule K A => z ∈ S) degreeZero)
      _root_.Submodule.mem_top
  let D := _root_.DecoratedBrauerMatchingSet K A F (_root_.Fin 5) (_root_.Fin 1)
    positive negative
    (fun i => ⟨0, allEven (positive i : A)⟩)
    (fun i => ⟨0, allEven (negative i : A)⟩) 1 1
  let apply := (_root_.AffineFrobeniusBrauerPresentation K A F).1
  let zero (boundary : _root_.Nat × _root_.Nat) :=
    apply (.inr (.inl (.inl boundary))) (fun j => _root_.Fin.elim0 j)
  let Hom (boundary : _root_.Nat × _root_.Nat) := type_of% (zero boundary)
  let b : Hom (0, 0) := (_root_.RightTokenClosure K A F purelyEven).1 0 a
  let identity : Hom (1, 1) := apply (.inl (.inl 1)) (fun j => _root_.Fin.elim0 j)
  let tensorWith (H : _root_.Nat × _root_.Nat → Type)
      (disjoint :
        ((i : _root_.Fin 2) → H (([(1, 1), (0, 0)] : _root_.List (_root_.Nat × _root_.Nat)).get i)) →
          H (1, 1))
      (left : H (1, 1)) (right : H (0, 0)) : H (1, 1) :=
    disjoint (fun i => by
      cases i using _root_.Fin.cases with
      | zero => exact left
      | succ j =>
        cases j using _root_.Fin.cases with
        | zero => exact right
        | succ k => exact _root_.Fin.elim0 k)
  let tensor := tensorWith Hom (apply (.inr (.inr (.inr ((1, 1), (0, 0))))))
  let token (label : A) : Hom (1, 1) :=
    apply (.inl (.inr (.inr label))) (fun j => _root_.Fin.elim0 j)
  let f : Hom (1, 1) := tensor (token 1) b
  let admissible : _root_.Set (Hom (1, 1)) := D.2.2.1
  (∃ iOne : _root_.Fin 5, (positive iOne : A) = 1) ∧
  (∃ iA : _root_.Fin 5, (positive iA : A) = a) ∧
  f ∈ admissible ∧ f = tensor identity b ∧ f = zero (1, 1)
let G := _root_.Equiv.Perm (_root_.Fin 3)
let A := _root_.MonoidAlgebra _root_.Complex G
let data := _root_.ComplexS3GroupAlgebraData
let basis : _root_.Module.Basis G _root_.Complex A := data.2.1
let u : G := data.1.2.1
let v : G := data.1.2.2.1
let h : G := data.1.2.2.2
let a : A := data.2.2.1.1
let trace : _root_.LinearMap (_root_.RingHom.id _root_.Complex) A _root_.Complex :=
  data.2.2.2.1.1
let star : _root_.Module.End _root_.Complex A :=
  _root_.LinearEquiv.toLinearMap data.2.2.2.2.1.1
let grading : _root_.ZMod 2 → _root_.Submodule _root_.Complex A := data.2.2.2.2.2.1
∀ (F : _root_.SymmetricInvolutiveFrobeniusData _root_.Complex A)
  (hF : F.1 = grading ∧ F.2.1 = trace ∧ F.2.2.1 = star)
  (positive : _root_.Module.Basis (_root_.Fin 5) _root_.Complex
    (_root_.Module.End.eigenspace F.2.2.1 (1 : _root_.Complex)))
  (negative : _root_.Module.Basis (_root_.Fin 1) _root_.Complex
    (_root_.Module.End.eigenspace F.2.2.1 (-1 : _root_.Complex))),
  _root_.Set.range (fun i => (positive i : A)) = {basis 1, basis u, basis v, a, basis h + basis h⁻¹} →
  _root_.Set.range (fun i => (negative i : A)) = {basis h - basis h⁻¹} →
  let degreeZero : F.1 0 = ⊤ :=
    _root_.Eq.trans (_root_.congrFun hF.1 (0 : _root_.ZMod 2)) data.2.2.2.2.2.2.1
  let purelyEven : F.1 1 = ⊥ :=
    _root_.Eq.trans (_root_.congrFun hF.1 (1 : _root_.ZMod 2)) data.2.2.2.2.2.2.2
  witnessStatement _root_.Complex A F degreeZero purelyEven positive negative a

end

#print axioms DecoratedThroughStringWithZeroBubble
