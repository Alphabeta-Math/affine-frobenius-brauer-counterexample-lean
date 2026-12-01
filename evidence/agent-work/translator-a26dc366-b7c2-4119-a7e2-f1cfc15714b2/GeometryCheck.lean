import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Basic

example :
  let r : Nat := 2
  let s : Nat := 2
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
    | .inl _ => _root_.False
    | .inr (.inl b) => b = a
    | .inr (.inr b) => b = a
  let crossingOf (a b : Endpoint) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl (x, y) => (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    | .inr _ => _root_.False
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
    | .inr (.inr _) => _root_.True
    | _ => _root_.False
  let isCap (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inl _) => _root_.True
    | _ => _root_.False
  let InBand (lower upper : _root_.List Tile) : Prop :=
    (∀ tile ∈ lower, ¬ isCup tile) ∧ (∀ tile ∈ upper, ¬ isCap tile)
  let Representative (m : Matching) :=
    {word : _root_.List Tile //
      connects (bottom m) (top m) word ∧ NormalWord m word}
  let Cut (m : Matching) (rep : Representative m) :=
    Σ middle : _root_.List Endpoint,
      {halves : _root_.List Tile × _root_.List Tile //
        rep.1 = halves.1 ++ halves.2 ∧
        connects (bottom m) middle halves.1 ∧ connects middle (top m) halves.2}
  let cupTile : Tile := ([], [0, 0], .inr (.inr 2))
  let capTile : Tile := ([2, 2], [], .inr (.inl 0))
  ∃ (m : Matching) (rep : Representative m),
    rep.1 = [cupTile, capTile] ∧ Nonempty (Cut m rep) ∧
      ∀ cut : Cut m rep, ¬ InBand cut.2.1.1 cut.2.1.2 := by
  intro r s Endpoint Matching StringOf component bottom top Move Tile inputWires outputWires
  intro beforeTile afterTile connects bendOn crossingOf allowedTile NormalWord
  intro isCup isCap InBand Representative Cut cupTile capTile
  let perm : Equiv.Perm Endpoint := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
  have permMatching : (∀ i : Endpoint, perm (perm i) = i) ∧
      (∀ i : Endpoint, perm i ≠ i) := by decide +revert
  let m : Matching := ⟨perm, permMatching⟩
  have wireEnds : connects (bottom m) (top m) [cupTile, capTile] := by
    change bottom m = beforeTile cupTile ∧
      afterTile cupTile = beforeTile capTile ∧ afterTile capTile = top m
    decide +revert
  have normal : NormalWord m [cupTile, capTile] := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl
      · change (2 : Endpoint) < m.1 2 ∧ r ≤ (2 : Endpoint).val ∧ r ≤ (m.1 2).val
        decide +revert
      · change (0 : Endpoint) < m.1 0 ∧ (0 : Endpoint).val < r ∧ (m.1 0).val < r
        decide +revert
    · intro a
      by_cases h0 : (0 : Endpoint) = a <;> by_cases h2 : (2 : Endpoint) = a
      · exact False.elim ((by decide +revert : (0 : Endpoint) ≠ 2) (h0.trans h2.symm))
      all_goals simp [bendOn, cupTile, capTile, h0, h2]
    · intro a b
      simp [crossingOf, cupTile, capTile]
  let rep : Representative m := ⟨[cupTile, capTile], wireEnds, normal⟩
  have lastCut : Cut m rep := ⟨top m, (rep.1, []), (List.append_nil rep.1).symm, rep.2.1, rfl⟩
  refine ⟨m, rep, rfl, ⟨lastCut⟩, ?_⟩
  rintro ⟨middle, ⟨⟨lower, upper⟩, split, _, _⟩⟩ h
  change [cupTile, capTile] = lower ++ upper at split
  cases lower with
  | nil =>
    change [cupTile, capTile] = upper at split
    subst upper
    exact h.2 capTile (by simp) trivial
  | cons t rest =>
    have ht : cupTile = t := (List.cons.inj split).1
    exact h.1 t (by simp) (ht ▸ trivial)
