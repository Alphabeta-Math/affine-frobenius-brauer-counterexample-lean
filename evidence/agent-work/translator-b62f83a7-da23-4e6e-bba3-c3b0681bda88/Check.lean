import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.BilinearForm.Properties

def endpointType : Prop :=
  ∀ (k : Type*) (G : Type*) [Field k] [Group G] [Finite G],
    let trace : LinearMap (RingHom.id k) (MonoidAlgebra k G) k :=
      LinearMap.comp (Finsupp.lapply (R := k) (M := k) (1 : G))
        (LinearEquiv.toLinearMap (MonoidAlgebra.coeffLinearEquiv k))
    let pairing : LinearMap.BilinForm k (MonoidAlgebra k G) :=
      LinearMap.compr₂ (LinearMap.mul k (MonoidAlgebra k G)) trace
    Module.Finite k (MonoidAlgebra k G) ∧
      (∀ x y z : MonoidAlgebra k G, pairing (x * y) z = pairing x (y * z)) ∧
      LinearMap.BilinForm.IsSymm pairing ∧
      LinearMap.BilinForm.Nondegenerate pairing

example (k : Type*) (G : Type*) [Field k] [Group G] (x y : MonoidAlgebra k G) :
    LinearMap.compr₂ (LinearMap.mul k (MonoidAlgebra k G))
      (LinearMap.comp (Finsupp.lapply (R := k) (M := k) (1 : G))
        (LinearEquiv.toLinearMap (MonoidAlgebra.coeffLinearEquiv k))) x y =
      MonoidAlgebra.coeff (x * y) (1 : G) := rfl

#print axioms endpointType
