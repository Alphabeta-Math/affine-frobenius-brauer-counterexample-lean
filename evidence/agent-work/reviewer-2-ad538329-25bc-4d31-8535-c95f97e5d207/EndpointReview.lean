import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.BilinearForm.Properties

universe u v

def translatedEndpoint : Prop :=
  ∀ (k : Type u) (G : Type v) [Field k] [Group G] [Finite G],
    let trace : LinearMap (RingHom.id k) (MonoidAlgebra k G) k :=
      LinearMap.comp (Finsupp.lapply (R := k) (M := k) (1 : G))
        (LinearEquiv.toLinearMap (MonoidAlgebra.coeffLinearEquiv k))
    let pairing : LinearMap.BilinForm k (MonoidAlgebra k G) :=
      LinearMap.compr₂ (LinearMap.mul k (MonoidAlgebra k G)) trace
    Module.Finite k (MonoidAlgebra k G) ∧
      (∀ x y z : MonoidAlgebra k G, pairing (x * y) z = pairing x (y * z)) ∧
      LinearMap.BilinForm.IsSymm pairing ∧
      LinearMap.BilinForm.Nondegenerate pairing

example : translatedEndpoint.{u, v} ↔
    ∀ (k : Type u) (G : Type v) [Field k] [Group G] [Finite G],
      let p := fun x y : MonoidAlgebra k G => (x * y).coeff (1 : G)
      Module.Finite k (MonoidAlgebra k G) ∧
        (∀ x y z : MonoidAlgebra k G, p (x * y) z = p x (y * z)) ∧
        (∀ x y : MonoidAlgebra k G, p x y = p y x) ∧
        (∀ x : MonoidAlgebra k G, (∀ y, p x y = 0) → x = 0) ∧
        (∀ y : MonoidAlgebra k G, (∀ x, p x y = 0) → y = 0) := by
  simp only [translatedEndpoint, LinearMap.BilinForm.isSymm_def]
  rfl
