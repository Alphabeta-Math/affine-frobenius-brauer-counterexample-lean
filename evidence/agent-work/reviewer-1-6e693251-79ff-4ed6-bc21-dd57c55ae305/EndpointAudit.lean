import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Group.End
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.GradedMonoid
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Eigenspace.Basic

noncomputable def ComplexS3GroupAlgebraData : (let G := Equiv.Perm (Fin 3)
let A := MonoidAlgebra Complex G
Σ permutations : G × G × G × G,
  Σ basis : Module.Basis G Complex A,
    {a : A // a = basis permutations.1 - basis permutations.2.1} ×
    {τ : A →ₗ[Complex] Complex // ∀ z : A, τ z = MonoidAlgebra.coeff z (1 : G)} ×
    {star : A ≃ₗ[Complex] A // ∀ (z : A) (g : G),
      MonoidAlgebra.coeff (star z) g = MonoidAlgebra.coeff z g⁻¹} ×
    {grading : ZMod 2 → Submodule Complex A // grading 0 = ⊤ ∧ grading 1 = ⊥}) :=
(let G := Equiv.Perm (Fin 3)
let A := MonoidAlgebra Complex G
let t : G := Equiv.swap 0 1
let u : G := Equiv.swap 1 2
let v : G := Equiv.swap 0 2
let h : G := t * u
let basis : Module.Basis G Complex A := MonoidAlgebra.basis G Complex
let a : A := basis t - basis u
let τ : A →ₗ[Complex] Complex :=
  (Finsupp.lapply (R := Complex) (1 : G)).comp
    (MonoidAlgebra.coeffLinearEquiv Complex).toLinearMap
let star : A ≃ₗ[Complex] A :=
  MonoidAlgebra.mapDomainLinearEquiv Complex Complex (Equiv.inv G)
let grading : ZMod 2 → Submodule Complex A := fun degree =>
  if degree = 0 then ⊤ else ⊥
⟨(t, u, v, h), basis,
  ⟨a, show a = basis t - basis u from rfl⟩,
  ⟨τ, show ∀ z : A, τ z = MonoidAlgebra.coeff z (1 : G) from fun _ => rfl⟩,
  ⟨star, show ∀ (z : A) (g : G),
    MonoidAlgebra.coeff (star z) g = MonoidAlgebra.coeff z g⁻¹ from
      fun z g => Finsupp.equivMapDomain_apply (Equiv.inv G) (MonoidAlgebra.coeff z) g⟩,
  ⟨grading, show grading 0 = ⊤ ∧ grading 1 = ⊥ from by
    constructor
    · exact ite_eq_left rfl
    · exact ite_eq_right (by decide)⟩⟩)

noncomputable def SymmetricInvolutiveFrobeniusData : (∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A], Type _) :=
(fun K A _ _ _ =>
  let sign (i j : ZMod 2) : K := (-1 : K) ^ (ZMod.val i * ZMod.val j)
  Σ grading : ZMod 2 → Submodule K A,
    Σ trace : LinearMap (RingHom.id K) A K,
      { involution : LinearMap (RingHom.id K) A A //
        (2 : K) ≠ 0 ∧
        Module.Finite K A ∧
        DirectSum.IsInternal grading ∧
        SetLike.GradedMonoid grading ∧
        (∀ a : A, a ∈ grading 1 → trace a = 0) ∧
        LinearMap.Nondegenerate (LinearMap.compr₂ (LinearMap.mul K A) trace) ∧
        (∀ (i j : ZMod 2) (a b : A), a ∈ grading i → b ∈ grading j →
          trace (a * b) = sign i j * trace (b * a)) ∧
        (∀ (i : ZMod 2) (a : A), a ∈ grading i → involution a ∈ grading i) ∧
        Function.Involutive (fun a : A => involution a) ∧
        (∀ (i j : ZMod 2) (a b : A), a ∈ grading i → b ∈ grading j →
          involution (a * b) = sign i j • (involution b * involution a)) ∧
        (∀ a : A, trace (involution a) = trace a) })

def AllAlgebraAndBasisHypotheses : Prop :=
let G := Equiv.Perm (Fin 3)
let A := MonoidAlgebra Complex G
let data := _root_.ComplexS3GroupAlgebraData
let t : G := data.1.1
let u : G := data.1.2.1
let v : G := data.1.2.2.1
let h : G := data.1.2.2.2
let basis : Module.Basis G Complex A := data.2.1
let a : A := data.2.2.1.1
let trace : LinearMap (RingHom.id Complex) A Complex := data.2.2.2.1.1
let star : Module.End Complex A := LinearEquiv.toLinearMap data.2.2.2.2.1.1
let grading : ZMod 2 → Submodule Complex A := data.2.2.2.2.2.1
let x : A := basis t * basis h⁻¹
let y : A := basis h
(∃ frobenius : _root_.SymmetricInvolutiveFrobeniusData Complex A,
  frobenius.1 = grading ∧ frobenius.2.1 = trace ∧ frobenius.2.2.1 = star) ∧
(∃ (positive : Module.Basis (Fin 5) Complex (Module.End.eigenspace star (1 : Complex)))
   (negative : Module.Basis (Fin 1) Complex (Module.End.eigenspace star (-1 : Complex))),
  Set.range (fun i => (positive i : A)) = {basis 1, basis u, basis v, a, basis h + basis h⁻¹} ∧
  Set.range (fun i => (negative i : A)) = {basis h - basis h⁻¹} ∧
  (∀ i, (positive i : A) ∈ grading 0) ∧
  (∀ i, (negative i : A) ∈ grading 0)) ∧
a ≠ 0 ∧ star a = a ∧ x * y = basis t ∧ y * x = basis u ∧ a = x * y - y * x

private theorem sourceCycle :
    let h := ComplexS3GroupAlgebraData.1.2.2.2
    h 0 = 1 ∧ h 1 = 2 ∧ h 2 = 0 := by decide

#check AllAlgebraAndBasisHypotheses
