import Lean
import BrauerCounterexample.AllAlgebraAndBasisHypotheses
import BrauerCounterexample.AdmissibleUndottedBubbleVanishes
import BrauerCounterexample.DecoratedBrauerMatchingSet
import BrauerCounterexample.RightTokenClosure
import BrauerCounterexample.ComplexS3GroupAlgebraData
import BrauerCounterexample.AffineFrobeniusBrauerPresentation

set_option maxHeartbeats 2000000
namespace ThroughStringWitness

abbrev Endpoint := Fin 2
abbrev Matching := {p : Equiv.Perm Endpoint // Function.Involutive p ∧ ∀ i, p i ≠ i}
abbrev Tile := List Endpoint × List Endpoint × ((Endpoint × Endpoint) ⊕ Endpoint ⊕ Endpoint)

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

abbrev Move := (Endpoint × Endpoint) ⊕ Endpoint ⊕ Endpoint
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
  -- A horizontal cut records the component of each wire, in left-to-right order.
  -- A tile swaps adjacent wires, caps adjacent wires, or creates a cup.
abbrev inputWires : Move → _root_.List Endpoint :=
    fun
    | .inl (a, b) => [a, b]
    | .inr (.inl a) => [a, a]
    | .inr (.inr _) => []
abbrev outputWires : Move → _root_.List Endpoint :=
    fun
    | .inl (a, b) => [b, a]
    | .inr (.inl _) => []
    | .inr (.inr a) => [a, a]
abbrev beforeTile (tile : Tile) : _root_.List Endpoint :=
    (tile.1 ++ inputWires tile.2.2) ++ tile.2.1
abbrev afterTile (tile : Tile) : _root_.List Endpoint :=
    (tile.1 ++ outputWires tile.2.2) ++ tile.2.1
abbrev connects (first last : _root_.List Endpoint) (word : _root_.List Tile) : Prop :=
    (_root_.List.rec (motive := fun _ => _root_.List Endpoint → Prop)
      (fun here => here = last)
      (fun tile _ rest here => here = beforeTile tile ∧ rest (afterTile tile)) word) first
abbrev bendOn (a : Endpoint) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl _ => _root_.False
    | .inr (.inl b) => b = a
    | .inr (.inr b) => b = a
abbrev crossingOf (a b : Endpoint) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl (x, y) => (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    | .inr _ => _root_.False
abbrev allowedTile (m : Matching) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl (a, b) => a ≠ b
    | .inr (.inl a) => a < m.1 a ∧ a.val < 1 ∧ (m.1 a).val < 1
    | .inr (.inr a) => a < m.1 a ∧ 1 ≤ a.val ∧ 1 ≤ (m.1 a).val
abbrev NormalWord (m : Matching) (word : _root_.List Tile) : Prop :=
    (∀ tile ∈ word, allowedTile m tile) ∧
    (∀ a : Endpoint, (word.filter (fun tile =>
      @_root_.Decidable.decide (bendOn a tile) (_root_.Classical.propDecidable _))).length ≤ 1) ∧
    (∀ a b : Endpoint, (word.filter (fun tile =>
      @_root_.Decidable.decide (crossingOf a b tile) (_root_.Classical.propDecidable _))).length ≤ 1)
abbrev Representative (m : Matching) :=
    {word : _root_.List Tile //
      connects (bottom m) (top m) word ∧ NormalWord m word}
abbrev Cut (m : Matching) (rep : Representative m) :=
    Σ middle : _root_.List Endpoint,
      {halves : _root_.List Tile × _root_.List Tile //
        rep.1 = halves.1 ++ halves.2 ∧
        connects (bottom m) middle halves.1 ∧ connects middle (top m) halves.2}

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

private theorem word_empty (m : Matching) (rep : Representative m) : rep.1 = [] := by
  rcases rep with ⟨word, connected, normal⟩
  cases word with
  | nil => rfl
  | cons tile rest =>
    exfalso
    have first : bottom m = beforeTile tile := connected.1
    have allowed : allowedTile m tile := normal.1 tile List.mem_cons_self
    have width := congrArg List.length first
    rw [bottom_eq] at width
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

private def verticalCut (m : Matching) (rep : Representative m) : Cut m rep :=
  ⟨[0], ([], []), word_empty m rep, bottom_eq m, (top_eq m).symm⟩

/-- The complete family of standard representatives at boundary (1,1). -/
def emptyFamily : ∀ m : Matching, Representative m :=
  fun m => ⟨[], (bottom_eq m).trans (top_eq m).symm, by
    refine ⟨?_, fun _ => Nat.zero_le 1, fun _ _ => Nat.zero_le 1⟩
    intro tile ht
    exact (List.not_mem_nil ht).elim⟩

private def representativeFamilyType {I : Type} {Output : I → Type}
    (_constructor : (i : I) → Output i) : Type := I

open Lean Meta Elab Tactic in
partial def compareType (a b : Expr) (fuel : Nat := 18) : MetaM Unit := do
  if fuel == 0 then
    logInfo m!"fuel: {a} vs {b}"
    return
  if ← withNewMCtxDepth (isDefEq a b) then return
  let aa ← withTransparency .all (whnf a)
  let bb ← withTransparency .all (whnf b)
  if ← withNewMCtxDepth (withTransparency .all (isDefEq aa bb)) then
    logInfo m!"full transparency solves {aa.getAppFn} vs {bb.getAppFn}"
    return
  match aa, bb with
  | .lam n t e i, .lam _ t' e' _ =>
    if ← withNewMCtxDepth (isDefEq t t') then
      withLocalDecl n i t fun x => compareType (e.instantiate1 x) (e'.instantiate1 x) (fuel - 1)
    else compareType t t' (fuel - 1)
  | .forallE n t e i, .forallE _ t' e' _ =>
    if ← withNewMCtxDepth (isDefEq t t') then
      withLocalDecl n i t fun x => compareType (e.instantiate1 x) (e'.instantiate1 x) (fuel - 1)
    else compareType t t' (fuel - 1)
  | _, _ =>
    if aa.getAppFn == bb.getAppFn && aa.getAppNumArgs == bb.getAppNumArgs && aa.getAppNumArgs > 0 then
      for (x, y) in aa.getAppArgs.zip bb.getAppArgs do compareType x y (fuel - 1)
    else
      logInfo m!"difference:\n{aa}\nversus\n{bb}"

open Lean Meta Elab Tactic in
elab "compare_empty" : tactic => withMainContext do
  let t ← getMainTarget
  let i ← inferType (mkConst `ThroughStringWitness.emptyFamily)
  compareType t i

example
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
    compare_empty
    intro m
    refine ⟨[], ?_, ?_⟩
    · exact (bottom_eq m).trans (top_eq m).symm
    · refine ⟨?_, fun _ => Nat.zero_le 1, fun _ _ => Nat.zero_le 1⟩
      intro tile ht
      exact (List.not_mem_nil ht).elim

end ThroughStringWitness
