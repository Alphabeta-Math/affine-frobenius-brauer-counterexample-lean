import Mathlib.Data.W.Basic
example : let X := Nat; let f := Nat.succ; X := by
  intro X f
  exact f 1
#check @Quotient.out
#check @Quotient.out_eq
#check @Quotient.exact
#check @WType.elim
#check @Fin.cases
#check @List.finRange
#check @Quotient.mk
