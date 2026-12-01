import Prerequisite
import Mathlib.LinearAlgebra.Eigenspace.Basic

set_option maxHeartbeats 2000000

noncomputable def probe (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) :=
  let P := _root_.AffineFrobeniusBrauerPresentation K A F
  let typeOf {T : Type _} (_ : T) : Type _ := T
  let Hom (b : Nat × Nat) := typeOf (P.1 (.inr (.inl (.inl b))) _root_.Fin.elim0)
  let identity (n : Nat) : Hom (n, n) := P.1 (.inl (.inl n)) _root_.Fin.elim0
  let cup : Hom (0, 2) := P.1 (.inl (.inr (.inl 0))) _root_.Fin.elim0
  let cap : Hom (2, 0) := P.1 (.inl (.inr (.inl 1))) _root_.Fin.elim0
  let cross : Hom (2, 2) := P.1 (.inl (.inr (.inl 2))) _root_.Fin.elim0
  let dot : Hom (1, 1) := P.1 (.inl (.inr (.inl 3))) _root_.Fin.elim0
  let token (a : A) : Hom (1, 1) := P.1 (.inl (.inr (.inr a))) _root_.Fin.elim0
  let stack {a b c : Nat} (lower : Hom (a, b)) (upper : Hom (b, c)) : Hom (a, c) :=
    P.1 (.inr (.inr (.inl (a, b, c))))
      (fun i => _root_.Fin.cases lower (fun j => _root_.Fin.cases upper (fun k => _root_.Fin.elim0 k) j) i)
  let tensor {a b c d : Nat} (left : Hom (a, b)) (right : Hom (c, d)) : Hom (a + c, b + d) :=
    P.1 (.inr (.inr (.inr ((a, b), (c, d)))))
      (fun i => _root_.Fin.cases left (fun j => _root_.Fin.cases right (fun k => _root_.Fin.elim0 k) j) i)
  let shift {a b c d : Nat} (h : a = c) (k : b = d) (f : Hom (a, b)) : Hom (c, d) :=
    _root_.Eq.mp (_root_.congrArg (fun n => Hom (n, d)) h)
      (_root_.Eq.mp (_root_.congrArg (fun n => Hom (a, n)) k) f)
  (identity, cup, cap, cross, dot, token, @stack, @tensor, @shift)

#check @Module.End.eigenspace
#check @Fin.castAdd
#check @Fin.natAdd
#check @List.finRange
#check @List.rec
#check @List.countP
#print axioms probe
