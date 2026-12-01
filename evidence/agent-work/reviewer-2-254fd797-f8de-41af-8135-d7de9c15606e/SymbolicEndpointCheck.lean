import Mathlib.Algebra.Algebra.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

universe uK uA uEnd

def CommutatorSpan (K : Type uK) (A : Type uA) [Field K] [Ring A] [Algebra K A] :
    Submodule K A :=
  Submodule.span K {c : A | ∃ a b : A, c = a * b - b * a}

def FactorizationStatement (K : Type uK) (A : Type uA) [Field K] [Ring A]
    [Algebra K A] (EndUnit : Type uEnd) (add : EndUnit → EndUnit → EndUnit)
    (scale : K → EndUnit → EndUnit) (β : Nat → A → EndUnit) : Prop :=
  let commutators := CommutatorSpan K A
  let Cocenter := HasQuotient.Quotient A commutators
  ∀ n : Nat,
    ∃! descend : Cocenter → EndUnit,
      (∀ a : A, descend (Submodule.mkQ commutators a) = β n a) ∧
      (∀ (k l : K) (x y : Cocenter),
        descend (k • x + l • y) = add (scale k (descend x)) (scale l (descend y)))

#check Submodule.mkQ_surjective
