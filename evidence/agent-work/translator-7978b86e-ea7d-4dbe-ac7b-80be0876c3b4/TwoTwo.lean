import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

set_option linter.unusedVariables false

def OrderedTwoTwoBand : Prop :=
  let r : _root_.Nat := 2
  let s : _root_.Nat := 2
  let Endpoint := _root_.Fin (r + s)
  let Matching := {p : _root_.Equiv.Perm Endpoint //
    _root_.Function.Involutive p ∧ ∀ i : Endpoint, p i ≠ i}
  let StringOf (m : Matching) := {i : Endpoint // i < m.1 i}
  let component (m : Matching) (i : Endpoint) : StringOf m :=
    ⟨_root_.Min.min i (m.1 i), by
      rcases _root_.lt_or_gt_of_ne (_root_.Ne.symm (m.2.2 i)) with h | h
      · rw [_root_.min_eq_left (_root_.le_of_lt h)]
        exact h
      · rw [_root_.min_eq_right (_root_.le_of_lt h), m.2.1 i]
        exact h⟩
  let bottom (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange r).map (fun i => (component m (_root_.Fin.castAdd s i)).1)
  let top (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange s).map (fun i => (component m (_root_.Fin.natAdd r i)).1)
  -- A horizontal cut records the component of each wire, in left-to-right order.
  -- A tile swaps adjacent wires, caps adjacent wires, or creates a cup.
  let Move := (Endpoint × Endpoint) ⊕ Endpoint ⊕ Endpoint
  let Tile := _root_.List Endpoint × _root_.List Endpoint × Move
  let inputWires : Move → _root_.List Endpoint :=
    fun
    | .inl (a, b) => [a, b]
    | .inr (.inl a) => [a, a]
    | .inr (.inr _) => []
  let outputWires : Move → _root_.List Endpoint :=
    fun
    | .inl (a, b) => [b, a]
    | .inr (.inl _) => []
    | .inr (.inr a) => [a, a]
  let beforeTile (tile : Tile) : _root_.List Endpoint :=
    (tile.1 ++ inputWires tile.2.2) ++ tile.2.1
  let afterTile (tile : Tile) : _root_.List Endpoint :=
    (tile.1 ++ outputWires tile.2.2) ++ tile.2.1
  let connects (first last : _root_.List Endpoint) (word : _root_.List Tile) : Prop :=
    (_root_.List.rec (motive := fun _ => _root_.List Endpoint → Prop)
      (fun here => here = last)
      (fun tile _ rest here => here = beforeTile tile ∧ rest (afterTile tile)) word) first
  let bendOn (a : Endpoint) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl _ => False
    | .inr (.inl b) => b = a
    | .inr (.inr b) => b = a
  let crossingOf (a b : Endpoint) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl (x, y) => (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    | .inr _ => False
  let allowedTile (m : Matching) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl (a, b) => a ≠ b
    | .inr (.inl a) => a < m.1 a ∧ a.val < r ∧ (m.1 a).val < r
    | .inr (.inr a) => a < m.1 a ∧ r ≤ a.val ∧ r ≤ (m.1 a).val
  let NormalWord (m : Matching) (word : _root_.List Tile) : Prop :=
    (∀ tile ∈ word, allowedTile m tile) ∧
    (∀ a : Endpoint, (word.filter (fun tile =>
      @_root_.Decidable.decide (bendOn a tile) (_root_.Classical.propDecidable _))).length ≤ 1) ∧
    (∀ a b : Endpoint, (word.filter (fun tile =>
      @_root_.Decidable.decide (crossingOf a b tile) (_root_.Classical.propDecidable _))).length ≤ 1)
  let isCup (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inr _) => True
    | _ => False
  let isCap (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inl _) => True
    | _ => False
  let InBand (lower upper : _root_.List Tile) : Prop :=
    (∀ tile ∈ lower, ¬ isCup tile) ∧ (∀ tile ∈ upper, ¬ isCap tile)
  let pairing : _root_.Equiv.Perm Endpoint :=
    (_root_.Equiv.swap 0 1).trans (_root_.Equiv.swap 2 3)
  let m : Matching := ⟨pairing,
    by intro i; fin_cases i <;> decide,
    by intro i; fin_cases i <;> decide⟩
    ∃ (middle : _root_.List Endpoint) (lower upper : _root_.List Tile),
        connects (bottom m) middle lower ∧ connects middle (top m) upper ∧
        NormalWord m (lower ++ upper) ∧ InBand lower upper

theorem orderedTwoTwoBand : OrderedTwoTwoBand := by
  unfold OrderedTwoTwoBand
  intro r s Endpoint Matching StringOf component bottom top Move Tile inputWires outputWires
  intro beforeTile afterTile connects bendOn crossingOf allowedTile NormalWord
  intro isCup isCap InBand pairing m
  let cap : Tile := ([], [], .inr (.inl 0))
  let cup : Tile := ([], [], .inr (.inr 2))
  refine ⟨[], [cap], [cup], ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, rfl⟩
  · exact ⟨rfl, by decide⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro tile ht
      change tile ∈ [cap, cup] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> decide
    · intro a
      let keeps : Tile → Bool :=
        fun t => @Decidable.decide (bendOn a t) (Classical.propDecidable _)
      change ([cap, cup].filter keeps).length ≤ 1
      have hcap : keeps cap ↔ (0 : Endpoint) = a := by simp [keeps, bendOn, cap]
      have hcup : keeps cup ↔ (2 : Endpoint) = a := by simp [keeps, bendOn, cup]
      by_cases h : (0 : Endpoint) = a
      · have hd : (0 : Endpoint) ≠ 2 := by decide
        have h' : ¬ keeps cup := fun k => hd (h.trans (hcup.mp k).symm)
        rw [List.filter_cons_of_pos (hcap.mpr h), List.filter_cons_of_neg h']
        exact Nat.le_refl 1
      · rw [List.filter_cons_of_neg (fun k => h (hcap.mp k))]
        exact List.length_filter_le keeps [cup]
    · intro a b
      simp [crossingOf, cap, cup]
  · constructor
    · intro t ht
      simp only [List.mem_singleton] at ht
      subst t
      exact id
    · intro t ht
      simp only [List.mem_singleton] at ht
      subst t
      exact id
