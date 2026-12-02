import BrauerCounterexample.DecoratedBrauerMatchingSet

run_cmd IO.FS.writeFile "/home/lazyinspirit/Projects/affine-frobenius-brauer-counterexample-lean/docs/research/prototypes/through-canonical-family/round2/minimal-abbrev-phase.txt" "imports complete"

set_option maxHeartbeats 2000000

namespace ThroughStringWitness

abbrev Endpoint := Fin 2
abbrev Matching := {p : Equiv.Perm Endpoint // Function.Involutive p ∧ ∀ i, p i ≠ i}

private theorem partner_bottom (m : Matching) : m.1 0 = 1 :=
  Fin.eq_one_of_ne_zero (m.1 0) (m.2.2 0)

private theorem partner_top (m : Matching) : m.1 1 = 0 :=
  (congrArg m.1 (partner_bottom m).symm).trans (m.2.1 0)

private theorem through_match_involutive : Function.Involutive (Equiv.swap (0 : Endpoint) 1) := by
  intro i
  exact congrArg (fun p : Equiv.Perm Endpoint => p i) (Equiv.swap_swap 0 1)

abbrev throughMatching : Matching :=
  ⟨Equiv.swap 0 1, through_match_involutive, by
    apply (Fin.forall_fin_two (p := fun i : Fin 2 => Equiv.swap 0 1 i ≠ i)).mpr
    constructor
    · rw [Equiv.swap_apply_left]; decide
    · rw [Equiv.swap_apply_right]; decide⟩
abbrev StringOf (m : Matching) := {i : Endpoint // i < m.1 i}
abbrev component (m : Matching) (i : Endpoint) : StringOf m :=
    ⟨_root_.Min.min i (m.1 i), by
      rcases _root_.lt_or_gt_of_ne (_root_.Ne.symm (m.2.2 i)) with h | h
      · rw [_root_.min_eq_left (_root_.le_of_lt h)]
        exact h
      · rw [_root_.min_eq_right (_root_.le_of_lt h), m.2.1 i]
        exact h⟩
abbrev bottom (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange 1).map (fun i => (component m (_root_.Fin.castAdd 1 i)).1)
abbrev top (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange 1).map (fun i => (component m (_root_.Fin.natAdd 1 i)).1)

-- A certified (1,1) representative necessarily draws the manuscript's
-- vertical strand. The two boundary lists name the same component.
private theorem bottom_eq (m : Matching) : bottom m = [0] := by
  change [min 0 (m.1 0)] = [0]
  rw [partner_bottom]
  rfl

private theorem top_eq (m : Matching) : top m = [0] := by
  change [min 1 (m.1 1)] = [0]
  rw [partner_top]
  rfl

private abbrev representativeFamilyType {I : Type} {Output : I → Type}
    (_constructor : (i : I) → Output i) : Type := I

/-- Supply the complete family of vertical representatives to the native D constructor. -/
def completeThroughStringFamily
    (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (JPlus JMinus : Type)
    (positive : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
    (negative : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1)))
    (hPlus : ∀ i : JPlus, ∃ p : ZMod 2, (positive i : A) ∈ F.1 p)
    (hMinus : ∀ i : JMinus, ∃ p : ZMod 2, (negative i : A) ∈ F.1 p) :
    representativeFamilyType (_root_.DecoratedBrauerMatchingSet K A F JPlus JMinus
      positive negative hPlus hMinus 1 1) := by
  unfold representativeFamilyType
  intro m
  refine ⟨[], (bottom_eq m).trans (top_eq m).symm, ?_⟩
  refine ⟨?_, fun _ => Nat.zero_le 1, fun _ _ => Nat.zero_le 1⟩
  intro tile ht
  exact (List.not_mem_nil ht).elim

private theorem native_word_empty
    (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (JPlus JMinus : Type)
    (positive : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
    (negative : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1)))
    (hPlus : ∀ i : JPlus, ∃ p : ZMod 2, (positive i : A) ∈ F.1 p)
    (hMinus : ∀ i : JMinus, ∃ p : ZMod 2, (negative i : A) ∈ F.1 p) :
    let constructD := _root_.DecoratedBrauerMatchingSet K A F JPlus JMinus
      positive negative hPlus hMinus 1 1
    ∀ (rep : representativeFamilyType constructD) (m : Matching), (rep m).1 = [] := by
  intro constructD rep m
  have wf := (rep m).2
  generalize (rep m).1 = word at wf ⊢
  cases word with
  | nil => rfl
  | cons tile rest =>
    exfalso
    have width := congrArg List.length wf.1.1
    have allowed := wf.2.1 tile List.mem_cons_self
    rcases tile with ⟨left, right, move⟩
    rcases move with ⟨a, b⟩ | (a | a)
    · change 1 = ((left ++ [a,b]) ++ right).length at width
      simp only [List.length_append, List.length_cons, List.length_nil] at width
      omega
    · change 1 = ((left ++ [a,a]) ++ right).length at width
      simp only [List.length_append, List.length_cons, List.length_nil] at width
      omega
    · change a < m.1 a ∧ 1 ≤ a.val ∧ 1 ≤ (m.1 a).val at allowed
      have ha : a.val < (m.1 a).val := allowed.1
      have hb := (m.1 a).isLt
      omega


/-- All source-certified (1,1) representative families have the same empty words.
Reuses the checked GeometryVerified empty-word proof; no rendering assumption. -/
private theorem family_eq_canonical
    (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (JPlus JMinus : Type)
    (positive : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
    (negative : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1)))
    (hPlus : ∀ i : JPlus, ∃ p : ZMod 2, (positive i : A) ∈ F.1 p)
    (hMinus : ∀ i : JMinus, ∃ p : ZMod 2, (negative i : A) ∈ F.1 p) :
    let constructD := _root_.DecoratedBrauerMatchingSet K A F JPlus JMinus
      positive negative hPlus hMinus 1 1
    ∀ rep : representativeFamilyType constructD,
      rep = completeThroughStringFamily K A F JPlus JMinus positive negative hPlus hMinus := by
  intro constructD rep
  run_tac liftM (IO.FS.writeFile "/home/lazyinspirit/Projects/affine-frobenius-brauer-counterexample-lean/docs/research/prototypes/through-canonical-family/round2/minimal-abbrev-phase.txt" "family proof introduced")
  let canonical : representativeFamilyType constructD :=
    completeThroughStringFamily K A F JPlus JMinus positive negative hPlus hMinus
  change rep = canonical
  -- Keep the chosen value abstract: the empty-word theorem applies to every family.
  run_tac liftM (IO.FS.writeFile "/home/lazyinspirit/Projects/affine-frobenius-brauer-counterexample-lean/docs/research/prototypes/through-canonical-family/round2/minimal-abbrev-phase.txt" "before canonical value abstraction")
  clear_value canonical
  run_tac liftM (IO.FS.writeFile "/home/lazyinspirit/Projects/affine-frobenius-brauer-counterexample-lean/docs/research/prototypes/through-canonical-family/round2/minimal-abbrev-phase.txt" "before family type wrapper reduction")
  dsimp only [representativeFamilyType] at rep canonical ⊢
  run_tac liftM (IO.FS.writeFile "/home/lazyinspirit/Projects/affine-frobenius-brauer-counterexample-lean/docs/research/prototypes/through-canonical-family/round2/minimal-abbrev-phase.txt" "before funext")
  funext m
  run_tac liftM (IO.FS.writeFile "/home/lazyinspirit/Projects/affine-frobenius-brauer-counterexample-lean/docs/research/prototypes/through-canonical-family/round2/minimal-abbrev-phase.txt" "after funext before subtype ext")
  apply Subtype.ext
  run_tac liftM (IO.FS.writeFile "/home/lazyinspirit/Projects/affine-frobenius-brauer-counterexample-lean/docs/research/prototypes/through-canonical-family/round2/minimal-abbrev-phase.txt" "after subtype ext before empty trans")
  exact (native_word_empty K A F JPlus JMinus positive negative hPlus hMinus rep m).trans
    (native_word_empty K A F JPlus JMinus positive negative hPlus hMinus canonical m).symm

#print axioms family_eq_canonical

end ThroughStringWitness
