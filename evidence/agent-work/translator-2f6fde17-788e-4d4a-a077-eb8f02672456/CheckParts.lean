import CheckSignatures

set_option maxHeartbeats 400000
set_option pp.deepTerms false

section
variable (rightTokenClosure : RightTokenClosureSignature)
variable (decoratedBrauerMatchingSet : DecoratedBrauerMatchingSetSignature)
variable (K A : Type) [Field K] [Ring A] [Algebra K A]
variable (F : SymmetricInvolutiveFrobeniusData K A)

noncomputable abbrev witnessApply := (AffineFrobeniusBrauerPresentation K A F).1

noncomputable abbrev witnessZero (boundary : Nat × Nat) :=
  witnessApply K A F (.inr (.inl (.inl boundary))) (fun j => Fin.elim0 j)

noncomputable abbrev witnessHom (boundary : Nat × Nat) := type_of% (witnessZero K A F boundary)

#eval IO.eprintln "Hom presentation connected"

noncomputable def witnessIdentity : witnessHom K A F (1, 1) :=
  witnessApply K A F (.inl (.inl 1)) (fun j => Fin.elim0 j)

noncomputable def witnessToken (label : A) : witnessHom K A F (1, 1) :=
  witnessApply K A F (.inl (.inr (.inr label))) (fun j => Fin.elim0 j)

#eval IO.eprintln "Strand connected"

noncomputable def witnessTensor (left : witnessHom K A F (1, 1))
    (right : witnessHom K A F (0, 0)) : witnessHom K A F (1, 1) :=
  let boundaries : List (Nat × Nat) := [(1, 1), (0, 0)]
  let input (j : Fin boundaries.length) := witnessHom K A F (boundaries.get j)
  witnessApply K A F (.inr (.inr (.inr ((1, 1), (0, 0)))))
    (fun i => Fin.cases (motive := input) left
      (Fin.cases (motive := fun j => input j.succ) right (fun j => Fin.elim0 j)) i)

#eval IO.eprintln "Tensor connected"

noncomputable def witnessBubble (purelyEven : F.1 1 = ⊥) (a : A) : witnessHom K A F (0, 0) :=
  (rightTokenClosure K A F purelyEven).1 0 a

#eval IO.eprintln "Closure connected"

noncomputable def witnessSet
    (positive : Module.Basis (Fin 5) K (Module.End.eigenspace F.2.2.1 1))
    (negative : Module.Basis (Fin 1) K (Module.End.eigenspace F.2.2.1 (-1)))
    (pEven : ∀ i : Fin 5, ∃ p : ZMod 2, (positive i : A) ∈ F.1 p)
    (nEven : ∀ i : Fin 1, ∃ p : ZMod 2, (negative i : A) ∈ F.1 p) :
    Set (witnessHom K A F (1, 1)) :=
  (decoratedBrauerMatchingSet K A F (Fin 5) (Fin 1) positive negative pEven nEven 1 1).2.2.1

#eval IO.eprintln "Set connected"
end
