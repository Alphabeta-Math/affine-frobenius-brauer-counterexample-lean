import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.GradedMonoid
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.RingTheory.Finiteness.Defs

set_option maxHeartbeats 2000000

/-
Implements §1 of the Alphabeta manuscript and arXiv:2403.09103v2,
Definitions 2.1–2.2 (pp. 4–5), using the reviewed dependent-sum encoding.
Lean packages the grading and linear maps as data and the source identities
as properties of the involution subtype. DirectSum.IsInternal gives the
internal decomposition and SetLike.GradedMonoid gives the grading rules for
the unit and multiplication. The odd summand is killed by the trace.
The Frobenius form is LinearMap.mul composed with the trace, so evaluating
it at a and b gives trace (a * b).

The confirmed literature defect concerns arXiv:2403.09103v2,
Conjecture 4.4 (p. 21) and the set from Definition 4.3 (p. 20).
The manuscript's C[S3] example gives a decorated through-string with an
admissible undotted bubble. Its label (12) − (23) is a commutator, and
internal cyclicity kills its token closure. This zero member contradicts
the basis claim. The counterexample leaves the source definitions of the
permitted data intact.
-/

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

-- Check the coordinator's proposed suppliers and the concrete pairing.
#check LinearMap.mul
#check LinearMap.compr₂_apply
#check DirectSum.IsInternal
#check SetLike.GradedMonoid
#check LinearMap.Nondegenerate

example (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A]
    (trace : LinearMap (RingHom.id K) A K) (a b : A) :
    LinearMap.compr₂ (LinearMap.mul K A) trace a b = trace (a * b) :=
  LinearMap.compr₂_apply (LinearMap.mul K A) trace a b

#check @SymmetricInvolutiveFrobeniusData
#print axioms SymmetricInvolutiveFrobeniusData
