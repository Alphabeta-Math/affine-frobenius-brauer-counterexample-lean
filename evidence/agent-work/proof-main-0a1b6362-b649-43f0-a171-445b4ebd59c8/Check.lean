import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Group.End
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic

set_option maxHeartbeats 2000000

-- Manuscript §3, equation (5). The Fin 3 indices 0, 1, 2 encode the
-- labels 1, 2, 3. Permutation multiplication composes right to left,
-- so the product of the first two swaps is the stated 3-cycle.
-- The standard basis indexes the group terms. Evaluation of its coefficient
-- function at the group identity gives the trace. The coefficient formula
-- for inversion follows from Finsupp.equivMapDomain_apply, since inversion
-- is its own inverse. The reindexing is complex-linear.
-- The ZMod 2 grading puts the entire algebra in degree zero.
--
-- Literature defect used by the manuscript (Samchuck-Schnarch,
-- arXiv:2403.09103v2, Definition 4.3, p. 20 and Conjecture 4.4, p. 21).
-- The selected plus-eigenbasis element a = (12) - (23) is a commutator.
-- Token-slide cyclicity kills its bubble, giving a zero member of the
-- printed proposed basis. The manuscript uses an admissible undotted
-- bubble. The diagrammatic argument and basis refutation belong to the
-- later endpoints. A corrected cocenter-based basis claim remains open.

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
) :=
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

private theorem h_cycle :
    let h := ComplexS3GroupAlgebraData.1.2.2.2
    h 0 = 1 ∧ h 1 = 2 ∧ h 2 = 0 := by
  decide

#print axioms ComplexS3GroupAlgebraData
