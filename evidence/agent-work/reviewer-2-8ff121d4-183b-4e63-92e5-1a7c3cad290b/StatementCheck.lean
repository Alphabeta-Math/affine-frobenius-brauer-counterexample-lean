import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Group.End
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

noncomputable def ComplexS3GroupAlgebraData :
let G := Equiv.Perm (Fin 3)
let A := MonoidAlgebra Complex G
Σ permutations : G × G × G × G,
  Σ basis : Module.Basis G Complex A,
    {a : A // a = basis permutations.1 - basis permutations.2.1} ×
    {τ : A →ₗ[Complex] Complex // ∀ z : A, τ z = MonoidAlgebra.coeff z (1 : G)} ×
    {star : A ≃ₗ[Complex] A // ∀ (z : A) (g : G),
      MonoidAlgebra.coeff (star z) g = MonoidAlgebra.coeff z g⁻¹} ×
    {grading : ZMod 2 → Submodule Complex A // grading 0 = ⊤ ∧ grading 1 = ⊥} :=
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

def InversionEigenspaceDescription : Prop :=
let data := _root_.ComplexS3GroupAlgebraData
let t := data.1.1
let u := data.1.2.1
let v := data.1.2.2.1
let h := data.1.2.2.2
let basis := data.2.1
let star := LinearEquiv.toLinearMap data.2.2.2.2.1.1
Module.End.eigenspace star (1 : Complex) =
  Submodule.span Complex {basis 1, basis t, basis u, basis v, basis h + basis (h⁻¹)} ∧
Module.End.eigenspace star (-1 : Complex) =
  Submodule.span Complex {basis h - basis (h⁻¹)}

noncomputable def standardBasis :
    Module.Basis (Equiv.Perm (Fin 3)) Complex
      (MonoidAlgebra Complex (Equiv.Perm (Fin 3))) :=
  MonoidAlgebra.basis (Equiv.Perm (Fin 3)) Complex

noncomputable def linearInversion :
    Module.End Complex (MonoidAlgebra Complex (Equiv.Perm (Fin 3))) :=
  (MonoidAlgebra.mapDomainLinearEquiv Complex Complex
    (Equiv.inv (Equiv.Perm (Fin 3)))).toLinearMap

example : InversionEigenspaceDescription =
    (let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1
     let u : Equiv.Perm (Fin 3) := Equiv.swap 1 2
     let v : Equiv.Perm (Fin 3) := Equiv.swap 0 2
     let h := t * u
     Module.End.eigenspace linearInversion (1 : Complex) =
       Submodule.span Complex
         {standardBasis 1, standardBasis t, standardBasis u, standardBasis v,
           standardBasis h + standardBasis (h⁻¹)} ∧
     Module.End.eigenspace linearInversion (-1 : Complex) =
       Submodule.span Complex {standardBasis h - standardBasis (h⁻¹)}) := rfl
