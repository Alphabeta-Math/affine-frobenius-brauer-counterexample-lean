import BrauerCounterexample.ComplexS3GroupAlgebraData
import BrauerCounterexample.FiniteGroupAlgebraIdentityTrace



set_option maxHeartbeats 2000000 in
theorem GroupBasisTraceDuality : (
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
) :=
(by
  -- Literature scope: Samchuck–Schnarch, arXiv:2403.09103v2,
  -- Definition 4.3 (p. 20) and Conjecture 4.4 (p. 21) admit a zero
  -- proposed basis member. The token label (12) - (23) is a commutator,
  -- and internal closure cyclicity kills its admissible undotted bubble
  -- in the manuscript. The diagrammatic refutation is a later endpoint.
  intro G A basis trace pairing
  have basis_single (g : G) : basis g = MonoidAlgebra.single g 1 :=
    MonoidAlgebra.basis_apply Complex g
  have trace_coeff (z : A) : trace z = MonoidAlgebra.coeff z (1 : G) :=
    ComplexS3GroupAlgebraData.2.2.2.1.2 z
  -- Proposition 3.1, step 1. The group algebra laws are the installed ring laws.
  refine ⟨mul_assoc, fun x => ⟨one_mul x, mul_one x⟩, ?_, ?_, ?_, ?_⟩
  · -- The standard basis has one element for each permutation of three labels.
    rw [Module.finrank_eq_card_basis basis]
    change Fintype.card (Equiv.Perm (Fin 3)) = 6
    rw [Fintype.card_perm, Fintype.card_fin]
    rfl
  · -- Alphabeta Math step 1.1 with labels g⁻¹ and k. The inverse basis
    -- vector is on the left, as in the manuscript's dual-basis equation.
    intro g k
    rw [trace_coeff, basis_single, basis_single, MonoidAlgebra.single_mul_single,
      one_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [inv_mul_eq_one]
  · -- Specialize the checked finite-group pairing theorem. Its trace is
    -- definitionally the concrete trace. The supplier tests inverse basis
    -- coordinates on both sides, implementing the permutation matrix argument.
    exact (FiniteGroupAlgebraIdentityTrace Complex (Equiv.Perm (Fin 3))).2.2.2
  · -- The final sentence of step 1 tests an arbitrary element against the
    -- inverse basis vector on the right and uses the given nonzero coefficient.
    intro z g h
    have hcoeff : trace (z * basis g⁻¹) = MonoidAlgebra.coeff z g := by
      rw [trace_coeff, basis_single, MonoidAlgebra.coeff_mul_single_apply,
        one_mul, inv_inv, mul_one]
    exact ⟨hcoeff, hcoeff.symm ▸ h⟩)
