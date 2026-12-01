import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Group.End
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank

noncomputable def ComplexS3GroupAlgebraData : (
let G := Equiv.Perm (Fin 3)
let A := MonoidAlgebra Complex G
Σ permutations : G × G × G × G,
  Σ basis : Module.Basis G Complex A,
    {a : A // a = basis permutations.1 - basis permutations.2.1} ×
    {τ : A →ₗ[Complex] Complex // ∀ z : A, τ z = MonoidAlgebra.coeff z (1 : G)} ×
    {star : A ≃ₗ[Complex] A // ∀ (z : A) (g : G),
      MonoidAlgebra.coeff (star z) g = MonoidAlgebra.coeff z g⁻¹} ×
    {grading : ZMod 2 → Submodule Complex A // grading 0 = ⊤ ∧ grading 1 = ⊥}
) := (
let G := Equiv.Perm (Fin 3)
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
    · exact ite_eq_right (by decide)⟩⟩
)

def GroupBasisTraceDuality : Prop :=
  let G := Equiv.Perm (Fin 3)
  let A := MonoidAlgebra Complex G
  let basis : Module.Basis G Complex A := ComplexS3GroupAlgebraData.2.1
  let trace : LinearMap (RingHom.id Complex) A Complex :=
    ComplexS3GroupAlgebraData.2.2.2.1.1
  let pairing : LinearMap.BilinForm Complex A :=
    LinearMap.compr₂ (LinearMap.mul Complex A) trace
  (∀ x y z : A, (x * y) * z = x * (y * z)) ∧
    (∀ x : A, 1 * x = x ∧ x * 1 = x) ∧
    Module.finrank Complex A = 6 ∧
    (∀ g k : G, trace (basis g⁻¹ * basis k) = (if g = k then 1 else 0)) ∧
    LinearMap.BilinForm.Nondegenerate pairing ∧
    (∀ (z : A) (g : G), MonoidAlgebra.coeff z g ≠ 0 →
      trace (z * basis g⁻¹) = MonoidAlgebra.coeff z g ∧
      trace (z * basis g⁻¹) ≠ 0)

abbrev G := Equiv.Perm (Fin 3)
abbrev A := MonoidAlgebra Complex G

example : ComplexS3GroupAlgebraData.2.1 = MonoidAlgebra.basis G Complex := rfl

example (z : A) : ComplexS3GroupAlgebraData.2.2.2.1.1 z =
    MonoidAlgebra.coeff z (1 : G) :=
  ComplexS3GroupAlgebraData.2.2.2.1.2 z

example (z : A) (g : G) : MonoidAlgebra.coeff
    (ComplexS3GroupAlgebraData.2.2.2.2.1.1 z) g =
    MonoidAlgebra.coeff z g⁻¹ :=
  ComplexS3GroupAlgebraData.2.2.2.2.1.2 z g

example (x y : A) :
    (LinearMap.compr₂ (LinearMap.mul Complex A)
      ComplexS3GroupAlgebraData.2.2.2.1.1) x y =
    MonoidAlgebra.coeff (x * y) (1 : G) := rfl
