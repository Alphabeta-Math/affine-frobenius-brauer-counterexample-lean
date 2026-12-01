import MackeyDiagrams.DotLabels
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic

private noncomputable def ComplexS3GroupAlgebraData :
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

private def translatedEndpoint : Prop :=
  let G := Equiv.Perm (Fin 3)
  let A := MonoidAlgebra Complex G
  let a : A := ComplexS3GroupAlgebraData.2.2.1.1
  let star : A ≃ₗ[Complex] A := ComplexS3GroupAlgebraData.2.2.2.2.1.1
  let H : Subgroup G := ⊥
  let K : Subgroup G := ⊤
  let strand : MackeyDiagrams.ConjEmbedding H K :=
    MackeyDiagrams.ConjEmbedding.ofConjugator (1 : G) (fun _ => Subgroup.mem_top _)
  let reindex : MonoidAlgebra Complex K ≃+* A :=
    MonoidAlgebra.mapDomainRingEquiv Complex (Subgroup.topEquiv (G := G))
  ∃ index : MackeyDiagrams.Dot strand strand ≃ G,
    let coords : MackeyDiagrams.DotLabel Complex strand strand ≃ₗ[Complex] G →₀ Complex :=
      Finsupp.domLCongr index
    let label : MackeyDiagrams.DotLabel Complex strand strand :=
      LinearEquiv.symm coords (MonoidAlgebra.coeff a)
    let drawing := MackeyDiagrams.DotLabel.upDrawing label
    let action := MackeyDiagrams.Biset.Hom.toLinearMap
      (MackeyDiagrams.ScopedDiagram.eval (MackeyDiagrams.LabelledDrawing.interpret drawing))
    (∀ d : MackeyDiagrams.Dot strand strand,
      index d = Subgroup.topEquiv (MackeyDiagrams.Dot.element d)) ∧
    (∀ z : A,
      reindex (MonoidAlgebra.ofCoeff (action (MonoidAlgebra.coeff (RingEquiv.symm reindex z)))) =
        z * a) ∧
    (∀ c : MackeyDiagrams.DotLabel Complex strand strand,
      coords (Finsupp.mapDomain MackeyDiagrams.Dot.inverse c) =
        MonoidAlgebra.coeff (star (MonoidAlgebra.ofCoeff (coords c))))
