import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.Finiteness.Defs

def translatedEndpoint : Prop :=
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

example (k G : Type*) [Field k] [Group G] (x y : MonoidAlgebra k G) :
    let trace : LinearMap (RingHom.id k) (MonoidAlgebra k G) k :=
      LinearMap.comp (Finsupp.lapply (R := k) (M := k) (1 : G))
        (LinearEquiv.toLinearMap (MonoidAlgebra.coeffLinearEquiv k))
    let pairing : LinearMap.BilinForm k (MonoidAlgebra k G) :=
      LinearMap.compr₂ (LinearMap.mul k (MonoidAlgebra k G)) trace
    pairing x y = (x * y).coeff (1 : G) := rfl
