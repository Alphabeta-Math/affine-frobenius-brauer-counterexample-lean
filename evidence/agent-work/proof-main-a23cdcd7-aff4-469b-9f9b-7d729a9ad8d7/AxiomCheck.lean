import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.BilinearForm.Properties

set_option maxHeartbeats 2000000

theorem FiniteGroupAlgebraIdentityTrace : (∀ (k : Type*) (G : Type*) [Field k] [Group G] [Finite G],
  let trace : LinearMap (RingHom.id k) (MonoidAlgebra k G) k :=
    LinearMap.comp (Finsupp.lapply (R := k) (M := k) (1 : G))
      (LinearEquiv.toLinearMap (MonoidAlgebra.coeffLinearEquiv k))
  let pairing : LinearMap.BilinForm k (MonoidAlgebra k G) :=
    LinearMap.compr₂ (LinearMap.mul k (MonoidAlgebra k G)) trace
  Module.Finite k (MonoidAlgebra k G) ∧
    (∀ x y z : MonoidAlgebra k G, pairing (x * y) z = pairing x (y * z)) ∧
    LinearMap.BilinForm.IsSymm pairing ∧
    LinearMap.BilinForm.Nondegenerate pairing) :=
(by
  intro k G _ _ _ trace pairing
  have pairing_apply (x y : MonoidAlgebra k G) :
      pairing x y = (x * y).coeff (1 : G) := rfl
  -- In Alphabeta Math step 3.1, the finite group basis supplies module finiteness.
  -- The remaining fields establish the three Frobenius form properties.
  refine ⟨Module.Finite.of_basis (MonoidAlgebra.basis G k), ?_, ?_, ?_⟩
  · -- In step 2.1, both pairings read the identity coefficient
    -- of the same triple product. The given form is bilinear by construction.
    intro x y z
    rw [pairing_apply, pairing_apply, mul_assoc]
  · -- For symmetry in step 2.1, expand the basis argument at the identity coefficient.
    -- Index both sums by the support of x and match the inverse-indexed terms.
    refine ⟨fun x y => ?_⟩
    rw [pairing_apply, pairing_apply, MonoidAlgebra.coeff_mul_apply_left,
      MonoidAlgebra.coeff_mul_apply_right]
    simp only [mul_one, one_mul]
    apply congrArg (fun f : G → k → k => x.coeff.sum f)
    funext g a
    exact mul_comm a (y.coeff g⁻¹)
  · -- For step 1.1, testing against each inverse basis vector reads off one
    -- coordinate, implementing the inverse permutation matrix without forming it.
    constructor
    · intro x hx
      apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro g
      change x.coeff g = 0
      have h := hx (MonoidAlgebra.single g⁻¹ 1)
      rw [pairing_apply] at h
      simpa only [MonoidAlgebra.coeff_mul_single_apply, one_mul, inv_inv, mul_one] using h
    · intro y hy
      apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro g
      change y.coeff g = 0
      have h := hy (MonoidAlgebra.single g⁻¹ 1)
      rw [pairing_apply] at h
      simpa only [MonoidAlgebra.coeff_single_mul_apply, mul_one, inv_inv, one_mul] using h)

#print axioms FiniteGroupAlgebraIdentityTrace
