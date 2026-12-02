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

/-- Supply the complete vertical family to the native D constructor. -/
def completeThroughStringFamily
    (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (JPlus JMinus : Type)
    (positive : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
    (negative : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1)))
    (hPlus : ∀ i : JPlus, ∃ p : ZMod 2, (positive i : A) ∈ F.1 p)
    (hMinus : ∀ i : JMinus, ∃ p : ZMod 2, (negative i : A) ∈ F.1 p) :
    representativeFamilyType (_root_.DecoratedBrauerMatchingSet K A F JPlus JMinus
      positive negative hPlus hMinus 1 1) :=
  by
    unfold representativeFamilyType
    exact emptyFamily
open AffineFrobeniusBrauerPresentation

section
variable {K A : Type} [Field K] [Ring A] [Algebra K A]
variable {F : _root_.SymmetricInvolutiveFrobeniusData K A}
variable {JPlus JMinus : Type}
abbrev Label (JPlus JMinus : Type) := JPlus ⊕ JMinus
abbrev labelValue
    (BPlus : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
    (BMinus : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1))) : (Label JPlus JMinus) → A := fun
    | .inl i => BPlus i
    | .inr i => BMinus i
abbrev Mark (JPlus JMinus : Type) := (Label JPlus JMinus) × _root_.Nat
abbrev Bubble (JPlus JMinus : Type) := {mark : (Mark JPlus JMinus) //
    match mark.1 with
    | .inl _ => _root_.Even mark.2
    | .inr _ => _root_.Odd mark.2}
abbrev isCup (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inr _) => _root_.True
    | _ => _root_.False
abbrev isCap (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inl _) => _root_.True
    | _ => _root_.False
  -- Each cup-cap pair straddles the bubble row, in either vertical order.
abbrev InBand (lower upper : _root_.List Tile) : Prop :=
    ∀ cupTile ∈ lower ++ upper, ∀ capTile ∈ lower ++ upper,
      isCup cupTile → isCap capTile →
      (cupTile ∈ lower ∧ capTile ∈ upper) ∨ (cupTile ∈ upper ∧ capTile ∈ lower)
abbrev Fits (JPlus JMinus : Type) (m : Matching) (rep : Representative m) (cut : Cut m rep)
      (bubbles : _root_.List (Bubble JPlus JMinus)) : Prop :=
    bubbles ≠ [] → InBand cut.2.1.1 cut.2.1.2
abbrev Decorations (JPlus JMinus : Type) (m : Matching) (rep : Representative m) :=
    Σ marks : StringOf m → (Mark JPlus JMinus), Σ bubbles : _root_.List (Bubble JPlus JMinus),
      {cut : Cut m rep // Fits JPlus JMinus m rep cut bubbles}
abbrev atCut (JPlus JMinus : Type) (m : Matching) (rep : Representative m)
      (marks : StringOf m → (Mark JPlus JMinus)) (bubbles : _root_.List (Bubble JPlus JMinus))
      (cut : Cut m rep) (fits : Fits JPlus JMinus m rep cut bubbles) : Decorations JPlus JMinus m rep :=
    ⟨marks, bubbles, cut, fits⟩
abbrev withoutBubbles (JPlus JMinus : Type) (m : Matching) (rep : Representative m)
      (marks : StringOf m → (Mark JPlus JMinus)) : Decorations JPlus JMinus m rep :=
    let lastCut : Cut m rep :=
      ⟨top m, (rep.1, []), (_root_.List.append_nil rep.1).symm, rep.2.1, rfl⟩
    atCut JPlus JMinus m rep marks [] lastCut (fun h => _root_.False.elim (h rfl))
abbrev Diagram (JPlus JMinus : Type) (representative : ∀ m : Matching, Representative m) :=
    Σ m : Matching, Decorations JPlus JMinus m (representative m)
  private noncomputable def renderVertical
      (BPlus : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
      (BMinus : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1))) {H : _root_.Nat × _root_.Nat → Type _}
      (identity : ∀ n : _root_.Nat, H (n, n))
      (cup : H (0, 2)) (cap : H (2, 0)) (cross : H (2, 2)) (dot : H (1, 1))
      (token : A → H (1, 1))
      (stack : ∀ {a b c : _root_.Nat}, H (a, b) → H (b, c) → H (a, c))
      (tensor : ∀ {a b c d : _root_.Nat}, H (a, b) → H (c, d) → H (a + c, b + d))
      (representative : ∀ m : Matching, Representative m)
      (d : Diagram JPlus JMinus representative) : H (1, 1) :=
    let shift {a b c d : _root_.Nat} (h : a = c) (k : b = d) (f : H (a, b)) : H (c, d) :=
      _root_.Eq.mp (_root_.congrArg (fun n => H (n, d)) h)
        (_root_.Eq.mp (_root_.congrArg (fun n => H (a, n)) k) f)
    let frame {a b : _root_.Nat} (left right : _root_.List Endpoint) (f : H (a, b)) :
        H (left.length + a + right.length, left.length + b + right.length) :=
      tensor (tensor (identity left.length) f) (identity right.length)
    let width (left wires right : _root_.List Endpoint) :
        left.length + wires.length + right.length = ((left ++ wires) ++ right).length := by
      simp only [_root_.List.length_append]
    let drawTile (tile : Tile) : H ((beforeTile tile).length, (afterTile tile).length) :=
      match tile with
      | (left, right, .inl (a, b)) =>
        shift (width left [a, b] right) (width left [b, a] right) (frame left right cross)
      | (left, right, .inr (.inl a)) =>
        shift (width left [a, a] right) (width left [] right) (frame left right cap)
      | (left, right, .inr (.inr a)) =>
        shift (width left [] right) (width left [a, a] right) (frame left right cup)
    let drawWord (last : _root_.List Endpoint) (word : _root_.List Tile) :
        ∀ first : _root_.List Endpoint, connects first last word → H (first.length, last.length) :=
      _root_.List.rec (motive := fun word =>
        ∀ first : _root_.List Endpoint, connects first last word → H (first.length, last.length))
        (fun first h => shift (_root_.congrArg _root_.List.length h.symm) rfl (identity last.length))
        (fun tile _ drawRest first h =>
          stack (shift (_root_.congrArg _root_.List.length h.1.symm) rfl (drawTile tile))
            (drawRest (afterTile tile) h.2)) word
    let dotPower : _root_.Nat → H (1, 1) :=
      _root_.Nat.rec (identity 1) (fun _ power => stack power dot)
    let tokenWithDots (mark : Mark JPlus JMinus) : H (1, 1) :=
      stack (token (labelValue BPlus BMinus mark.1)) (dotPower mark.2)
    let row : ∀ n : _root_.Nat, (_root_.Fin n → H (1, 1)) → H (n, n) :=
      _root_.Nat.rec (fun _ => identity 0)
        (fun n preceding atPosition =>
          tensor (preceding (fun i => atPosition (_root_.Fin.castSucc i))) (atPosition (_root_.Fin.last n)))
    let bubbleMorphism (b : Bubble JPlus JMinus) : H (0, 0) :=
      stack (stack cup (tensor (identity 1) (tokenWithDots b.1))) cap
    let bubbleRow (bubbles : _root_.List (Bubble JPlus JMinus)) : H (0, 0) :=
      bubbles.foldr (fun b rest => tensor (bubbleMorphism b) rest) (identity 0)
    let m := d.1
    let marks := d.2.1
    -- Definition 4.3 permits a fixed order for each bubble chain.
    -- Multiset.toList chooses one list per permutation class, retaining multiplicities.
    let bubbles : _root_.List (Bubble JPlus JMinus) :=
      _root_.Multiset.toList (d.2.2.1 : _root_.Multiset (Bubble JPlus JMinus))
    let cut := d.2.2.2.1
    let middle := cut.1
    let halves := cut.2
    let lowerMarks : H (1, 1) := row 1 (fun i =>
      let j := _root_.Fin.castAdd 1 i
      let partner := m.1 j
      if 1 ≤ partner.val ∨ partner < j then tokenWithDots (marks (component m j))
      else identity 1)
    let upperMarks : H (1, 1) := row 1 (fun i =>
      let j := _root_.Fin.natAdd 1 i
      let partner := m.1 j
      if 1 ≤ partner.val ∧ j < partner then tokenWithDots (marks (component m j))
      else identity 1)
    let lowerWord : H (1, middle.length) :=
      shift (by simp [bottom]) rfl (drawWord middle halves.1.1 (bottom m) halves.2.2.1)
    let upperWord : H (middle.length, 1) :=
      shift rfl (by simp [top]) (drawWord (top m) halves.1.2 middle halves.2.2.2)
    stack (stack (stack (stack lowerMarks lowerWord)
      (tensor (identity middle.length) (bubbleRow bubbles))) upperWord) upperMarks

private theorem verticalFits (m : Matching) (rep : Representative m)
    (bubbles : List (Bubble JPlus JMinus)) :
    Fits JPlus JMinus m rep (verticalCut m rep) bubbles := by
  intro _ cupTile hc
  exact (List.not_mem_nil hc).elim

private theorem render_vertical_cut
    (positive : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
    (negative : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1)))
    {H : Nat × Nat → Type} (op : DiagramOperations K A H)
    (rep : ∀ m : Matching, Representative m) (m : Matching) (iOne iA : JPlus)
    (evenZero : Even (0 : Nat)) :
    let bubble : Bubble JPlus JMinus := ⟨(.inl iA, 0), evenZero⟩
    let d : Diagram JPlus JMinus rep := ⟨m, atCut JPlus JMinus m (rep m)
      (fun _ => (.inl iOne, 0)) [bubble] (verticalCut m (rep m)) (verticalFits m (rep m) [bubble])⟩
    let I := op.identity
    let S := op.stack (a := 1) (b := 1) (c := 1)
    let T := op.tensor (a := 1) (b := 1) (c := 0) (d := 0)
    let L := op.tensor (a := 0) (b := 0) (c := 1) (d := 1)
    let mark := fun i : JPlus => S (op.token (positive i : A)) (I 1)
    let closure : H (0, 0) := op.stack (a := 0) (b := 2) (c := 0)
      (op.stack (a := 0) (b := 2) (c := 2) op.cup
        (op.tensor (a := 1) (b := 1) (c := 1) (d := 1) (I 1) (mark iA))) op.cap
    renderVertical positive negative I op.cup op.cap op.cross op.dot op.token
      (@op.stack) (@op.tensor) rep d =
    S (S (S (S (L (I 0) (mark iOne)) (I 1))
      (T (I 1) (op.tensor (a := 0) (b := 0) (c := 0) (d := 0) closure (I 0))))
      (I 1)) (L (I 0) (I 1)) := by
  intro bubble d I S T L mark closure
  let drawBubble (b : Bubble JPlus JMinus) : H (0, 0) :=
    op.stack (a := 0) (b := 2) (c := 0)
      (op.stack (a := 0) (b := 2) (c := 2) op.cup
        (op.tensor (a := 1) (b := 1) (c := 1) (d := 1) (I 1)
          (S (op.token (labelValue positive negative b.1.1))
            (Nat.rec (I 1) (fun _ power => S power op.dot) b.1.2)))) op.cap
  let bubbleRow (bs : List (Bubble JPlus JMinus)) : H (0, 0) :=
    bs.foldr (fun b rest => op.tensor (a := 0) (b := 0) (c := 0) (d := 0) (drawBubble b) rest) (I 0)
  change S (S (S (S
      (L (I 0) (if 1 ≤ (m.1 0).val ∨ m.1 0 < 0 then mark iOne else I 1)) (I 1))
      (T (I 1) (bubbleRow (Multiset.toList ([bubble] : Multiset (Bubble JPlus JMinus))))))
      (I 1)) (L (I 0) (if 1 ≤ (m.1 1).val ∧ (1 : Endpoint) < m.1 1 then mark iOne else I 1)) = _
  rw [partner_bottom, partner_top, Multiset.coe_singleton, Multiset.toList_singleton]
  rw [if_pos (Or.inl (by decide)), if_neg (by decide)]
  rfl

end
end ThroughStringWitness
