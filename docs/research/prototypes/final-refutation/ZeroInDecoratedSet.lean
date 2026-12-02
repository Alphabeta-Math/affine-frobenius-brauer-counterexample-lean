import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Field.Defs

/-- The reviewed independence and basis predicates agree with the presented zero.
A member equal to that zero therefore rules out both predicates. -/
theorem zeroInDecoratedSet :
let LinearOperations (K : Type) := Σ V : Type, V × (V → V → V) × (K → V → V)
let hasLinearStructure (K : Type) [_root_.Field K] (H : LinearOperations K)
    (property : (additive : _root_.AddCommMonoid H.1) → @_root_.Module K H.1 _ additive → Prop) :
    Prop :=
  ∃ (additive : _root_.AddCommMonoid H.1) (module : @_root_.Module K H.1 _ additive),
    (letI := additive; (0 : H.1) = H.2.1 ∧ (fun x y : H.1 => x + y) = H.2.2.1) ∧
    (letI := additive; letI := module; (fun (c : K) (x : H.1) => c • x) = H.2.2.2) ∧
    property additive module
let independent (K : Type) [_root_.Field K] (H : LinearOperations K) (D : _root_.Set H.1) : Prop :=
  hasLinearStructure K H (fun additive module =>
    letI := additive
    letI := module
    _root_.LinearIndepOn K (_root_.id : H.1 → H.1) D)
let isBasis (K : Type) [_root_.Field K] (H : LinearOperations K) (D : _root_.Set H.1) : Prop :=
  hasLinearStructure K H (fun additive module =>
    letI := additive
    letI := module
    _root_.LinearIndepOn K (_root_.id : H.1 → H.1) D ∧ _root_.Submodule.span K D = ⊤)
∀ (K : Type) [Field K] (H : LinearOperations K) (D : Set H.1),
  H.2.1 ∈ D → ¬ independent K H D ∧ ¬ isBasis K H D
 := by
  intro LinearOperations hasLinearStructure independent isBasis K field H D zeroMember
  have excludesZero (additive : AddCommMonoid H.1) (module : @Module K H.1 _ additive)
      (zeroAgreement : letI := additive; (0 : H.1) = H.2.1)
      (indep : letI := additive; letI := module; LinearIndepOn K (id : H.1 → H.1) D) :
      False := by
    letI := additive
    letI := module
    have member : (0 : H.1) ∈ D := by
      rw [zeroAgreement]
      exact zeroMember
    exact indep.ne_zero member rfl
  constructor
  · rintro ⟨additive, module, ⟨zeroAgreement, _⟩, _, indep⟩
    exact excludesZero additive module zeroAgreement indep
  · rintro ⟨additive, module, ⟨zeroAgreement, _⟩, _, indep, _⟩
    exact excludesZero additive module zeroAgreement indep

#print axioms zeroInDecoratedSet
