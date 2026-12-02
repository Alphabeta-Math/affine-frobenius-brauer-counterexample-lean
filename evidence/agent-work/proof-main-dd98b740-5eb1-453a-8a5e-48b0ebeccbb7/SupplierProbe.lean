import BrauerCounterexample.CyclicTokenClosure

example (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (purelyEven : F.1 1 = ⊥) (a : A)
    (inSpan : a ∈ Submodule.span K {c : A | ∃ x y : A, c = x * y - y * x}) :
    (_root_.RightTokenClosure K A F purelyEven).1 0 a =
      (_root_.AffineFrobeniusBrauerPresentation K A F).1
        (.inr (.inl (.inl (0, 0)))) (fun j => Fin.elim0 j) :=
  (_root_.CyclicTokenClosure K A F purelyEven 0).2.2 a inSpan

#print axioms CyclicTokenClosure
