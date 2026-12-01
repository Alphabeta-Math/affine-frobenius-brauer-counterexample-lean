import Mathlib.Data.Multiset.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import BrauerCounterexample.ComplexS3GroupAlgebraData
import BrauerCounterexample.AffineFrobeniusBrauerPresentation

set_option maxHeartbeats 2000000

noncomputable def DecoratedBrauerMatchingSet : (
∀ (K : Type*) (A : Type*) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
  (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type*),
  let Eigenspace (eigenvalue : K) : _root_.Submodule K A :=
    _root_.Module.End.eigenspace F.2.2.1 eigenvalue
  ∀ (BPlus : _root_.Module.Basis JPlus K (Eigenspace 1))
    (BMinus : _root_.Module.Basis JMinus K (Eigenspace (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (BPlus i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (BMinus i : A) ∈ F.1 p)
    (r s : _root_.Nat),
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
  let Label := JPlus ⊕ JMinus
  let labelValue : Label → A := fun
    | .inl i => BPlus i
    | .inr i => BMinus i
  let Mark := Label × _root_.Nat
  let Bubble := {mark : Mark //
    match mark.1 with
    | .inl _ => _root_.Even mark.2
    | .inr _ => _root_.Odd mark.2}
  let isCup (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inr _) => _root_.True
    | _ => _root_.False
  let isCap (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inl _) => _root_.True
    | _ => _root_.False
  -- Each cup-cap pair straddles the bubble row, in either vertical order.
  let InBand (lower upper : _root_.List Tile) : Prop :=
    ∀ cupTile ∈ lower ++ upper, ∀ capTile ∈ lower ++ upper,
      isCup cupTile → isCap capTile →
      (cupTile ∈ lower ∧ capTile ∈ upper) ∨ (cupTile ∈ upper ∧ capTile ∈ lower)
  let Representative (m : Matching) :=
    {word : _root_.List Tile //
      connects (bottom m) (top m) word ∧ NormalWord m word}
  let Cut (m : Matching) (rep : Representative m) :=
    Σ middle : _root_.List Endpoint,
      {halves : _root_.List Tile × _root_.List Tile //
        rep.1 = halves.1 ++ halves.2 ∧
        connects (bottom m) middle halves.1 ∧ connects middle (top m) halves.2}
  let Fits (m : Matching) (rep : Representative m) (cut : Cut m rep)
      (bubbles : _root_.List Bubble) : Prop :=
    bubbles ≠ [] → InBand cut.2.1.1 cut.2.1.2
  let Decorations (m : Matching) (rep : Representative m) :=
    Σ marks : StringOf m → Mark, Σ bubbles : _root_.List Bubble,
      {cut : Cut m rep // Fits m rep cut bubbles}
  let atCut (m : Matching) (rep : Representative m)
      (marks : StringOf m → Mark) (bubbles : _root_.List Bubble)
      (cut : Cut m rep) (fits : Fits m rep cut bubbles) : Decorations m rep :=
    ⟨marks, bubbles, cut, fits⟩
  let withoutBubbles (m : Matching) (rep : Representative m)
      (marks : StringOf m → Mark) : Decorations m rep :=
    let lastCut : Cut m rep :=
      ⟨top m, (rep.1, []), (_root_.List.append_nil rep.1).symm, rep.2.1, rfl⟩
    atCut m rep marks [] lastCut (fun h => _root_.False.elim (h rfl))
  let Diagram (representative : ∀ m : Matching, Representative m) :=
    Σ m : Matching, Decorations m (representative m)
  let renderIn {H : _root_.Nat × _root_.Nat → Type _}
      (identity : ∀ n : _root_.Nat, H (n, n))
      (cup : H (0, 2)) (cap : H (2, 0)) (cross : H (2, 2)) (dot : H (1, 1))
      (token : A → H (1, 1))
      (stack : ∀ {a b c : _root_.Nat}, H (a, b) → H (b, c) → H (a, c))
      (tensor : ∀ {a b c d : _root_.Nat}, H (a, b) → H (c, d) → H (a + c, b + d))
      (representative : ∀ m : Matching, Representative m)
      (d : Diagram representative) : H (r, s) :=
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
    let tokenWithDots (mark : Mark) : H (1, 1) :=
      stack (token (labelValue mark.1)) (dotPower mark.2)
    let row : ∀ n : _root_.Nat, (_root_.Fin n → H (1, 1)) → H (n, n) :=
      _root_.Nat.rec (fun _ => identity 0)
        (fun n preceding atPosition =>
          tensor (preceding (fun i => atPosition (_root_.Fin.castSucc i))) (atPosition (_root_.Fin.last n)))
    let bubbleMorphism (b : Bubble) : H (0, 0) :=
      stack (stack cup (tensor (identity 1) (tokenWithDots b.1))) cap
    let bubbleRow (bubbles : _root_.List Bubble) : H (0, 0) :=
      bubbles.foldr (fun b rest => tensor (bubbleMorphism b) rest) (identity 0)
    let m := d.1
    let marks := d.2.1
    -- Definition 4.3 permits a fixed order for each bubble chain.
    -- Multiset.toList chooses one list per permutation class, retaining multiplicities.
    let bubbles : _root_.List Bubble :=
      _root_.Multiset.toList (d.2.2.1 : _root_.Multiset Bubble)
    let cut := d.2.2.2.1
    let middle := cut.1
    let halves := cut.2
    let lowerMarks : H (r, r) := row r (fun i =>
      let j := _root_.Fin.castAdd s i
      let partner := m.1 j
      if r ≤ partner.val ∨ partner < j then tokenWithDots (marks (component m j))
      else identity 1)
    let upperMarks : H (s, s) := row s (fun i =>
      let j := _root_.Fin.natAdd r i
      let partner := m.1 j
      if r ≤ partner.val ∧ j < partner then tokenWithDots (marks (component m j))
      else identity 1)
    let lowerWord : H (r, middle.length) :=
      shift (by simp [bottom]) rfl (drawWord middle halves.1.1 (bottom m) halves.2.2.1)
    let upperWord : H (middle.length, s) :=
      shift rfl (by simp [top]) (drawWord (top m) halves.1.2 middle halves.2.2.2)
    stack (stack (stack (stack lowerMarks lowerWord)
      (tensor (identity middle.length) (bubbleRow bubbles))) upperWord) upperMarks
  let P := _root_.AffineFrobeniusBrauerPresentation K A F
  let typeOf {T : Type _} (_ : T) : Type _ := T
  let Hom (b : _root_.Nat × _root_.Nat) := typeOf (P.1 (.inr (.inl (.inl b))) (fun i => _root_.Fin.elim0 i))
  let identity (n : _root_.Nat) : Hom (n, n) := P.1 (.inl (.inl n)) (fun i => _root_.Fin.elim0 i)
  let cup : Hom (0, 2) := P.1 (.inl (.inr (.inl 0))) (fun i => _root_.Fin.elim0 i)
  let cap : Hom (2, 0) := P.1 (.inl (.inr (.inl 1))) (fun i => _root_.Fin.elim0 i)
  let cross : Hom (2, 2) := P.1 (.inl (.inr (.inl 2))) (fun i => _root_.Fin.elim0 i)
  let dot : Hom (1, 1) := P.1 (.inl (.inr (.inl 3))) (fun i => _root_.Fin.elim0 i)
  let token (a : A) : Hom (1, 1) := P.1 (.inl (.inr (.inr a))) (fun i => _root_.Fin.elim0 i)
  let stack {a b c : _root_.Nat} (lower : Hom (a, b)) (upper : Hom (b, c)) : Hom (a, c) :=
    P.1 (.inr (.inr (.inl (a, b, c))))
      (fun i => _root_.Fin.cases lower (fun j => _root_.Fin.cases upper (fun k => _root_.Fin.elim0 k) j) i)
  let tensor {a b c d : _root_.Nat} (left : Hom (a, b)) (right : Hom (c, d)) : Hom (a + c, b + d) :=
    P.1 (.inr (.inr (.inr ((a, b), (c, d)))))
      (fun i => _root_.Fin.cases left (fun j => _root_.Fin.cases right (fun k => _root_.Fin.elim0 k) j) i)
  let evaluate (representative : ∀ m : Matching, Representative m) :
      Diagram representative → Hom (r, s) :=
    renderIn (H := Hom) identity cup cap cross dot token (@stack) (@tensor) representative
  -- The source fixes one normal word for every matching.
  ∀ givenRepresentative : (∀ m : Matching, Representative m),
  Σ representative : (∀ m : Matching, Representative m),
    Σ render : Diagram representative → Hom (r, s),
      {D : _root_.Set (Hom (r, s)) //
        (∀ d : Diagram representative, render d = evaluate representative d) ∧
        (∀ f : Hom (r, s), f ∈ D ↔ ∃ d : Diagram representative, render d = f) ∧
        (∀ (m : Matching) (marks : StringOf m → Mark) (bubbles : _root_.List Bubble)
          (cut : Cut m (representative m)) (fits : Fits m (representative m) cut bubbles),
          render ⟨m, atCut m (representative m) marks bubbles cut fits⟩ ∈ D) ∧
        (∀ (m : Matching) (marks : StringOf m → Mark),
          render ⟨m, withoutBubbles m (representative m) marks⟩ ∈ D) ∧
        representative = givenRepresentative}
) :=
fun K A _ _ _ F JPlus JMinus => by
  intro Eigenspace BPlus BMinus plusHomogeneous minusHomogeneous r s
  intro Endpoint Matching StringOf component bottom top Move Tile inputWires outputWires
  intro beforeTile afterTile connects bendOn crossingOf allowedTile NormalWord
  intro Label labelValue Mark Bubble isCup isCap InBand Representative Cut Fits
  intro Decorations atCut withoutBubbles Diagram renderIn
  intro P typeOf Hom identity cup cap cross dot token stack tensor evaluate
  intro representative
  let render := evaluate representative
  let D := _root_.Set.range render
  exact ⟨representative, render, D, ⟨
    (show ∀ d : Diagram representative, render d = evaluate representative d
      from fun _ => rfl),
    (show ∀ f : Hom (r, s), f ∈ D ↔ ∃ d : Diagram representative, render d = f
      from fun _ => _root_.Iff.rfl),
    (show ∀ (m : Matching) (marks : StringOf m → Mark) (bubbles : _root_.List Bubble)
        (cut : Cut m (representative m)) (fits : Fits m (representative m) cut bubbles),
        render ⟨m, atCut m (representative m) marks bubbles cut fits⟩ ∈ D
      from fun m marks bubbles cut fits =>
        ⟨⟨m, atCut m (representative m) marks bubbles cut fits⟩, rfl⟩),
    (show ∀ (m : Matching) (marks : StringOf m → Mark),
        render ⟨m, withoutBubbles m (representative m) marks⟩ ∈ D
      from fun m marks => ⟨⟨m, withoutBubbles m (representative m) marks⟩, rfl⟩),
    (show representative = representative from rfl)⟩⟩

def reviewedEndpoint : Prop :=
let representativeFamilyType {I : Type} {Output : I → Type}
    (_constructor : (i : I) → Output i) : Type := I
let LinearOperations (K : Type) := Σ V : Type, V × (V → V → V) × (K → V → V)
let homOperations (K A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (b : _root_.Nat × _root_.Nat) :
    LinearOperations K :=
  let apply := (_root_.AffineFrobeniusBrauerPresentation K A F).1
  let zero := apply (.inr (.inl (.inl b))) (fun j => _root_.Fin.elim0 j)
  let H := type_of% zero
  let add (x y : H) : H := apply (.inr (.inl (.inr (.inr (.inl b)))))
    (_root_.Fin.cases x (_root_.Fin.cases y (fun j => _root_.Fin.elim0 j)))
  let scale (c : K) (x : H) : H :=
    apply (.inr (.inl (.inr (.inl (b, c))))) (_root_.Fin.cases x (fun j => _root_.Fin.elim0 j))
  ⟨H, zero, add, scale⟩
let hasLinearStructure (K : Type) [_root_.Field K] (H : LinearOperations K)
    (property : (additive : _root_.AddCommMonoid H.1) → @_root_.Module K H.1 _ additive → Prop) :
    Prop :=
  ∃ (additive : _root_.AddCommMonoid H.1) (module : @_root_.Module K H.1 _ additive),
    (letI := additive; (0 : H.1) = H.2.1 ∧ (fun x y : H.1 => x + y) = H.2.2.1) ∧
    (letI := additive; letI := module; (fun (c : K) (x : H.1) => c • x) = H.2.2.2) ∧
    property additive module
let independent (K : Type) [_root_.Field K] (H : LinearOperations K) (D : _root_.Set H.1) : Prop :=
  hasLinearStructure K H (fun additive module =>
    letI := additive
    letI := module
    _root_.LinearIndepOn K (_root_.id : H.1 → H.1) D)
let isBasis (K : Type) [_root_.Field K] (H : LinearOperations K) (D : _root_.Set H.1) : Prop :=
  hasLinearStructure K H (fun additive module =>
    letI := additive
    letI := module
    _root_.LinearIndepOn K (_root_.id : H.1 → H.1) D ∧ _root_.Submodule.span K D = ⊤)
let decoratedSet (K A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type)
    (positive : _root_.Module.Basis JPlus K (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis JMinus K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (positive i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (negative i : A) ∈ F.1 p)
    (r s : _root_.Nat) :=
  let constructD := _root_.DecoratedBrauerMatchingSet K A F JPlus JMinus positive negative
    plusHomogeneous minusHomogeneous r s
  fun (givenRepresentative : representativeFamilyType constructD) =>
    (constructD givenRepresentative).2.2.1
let smallUniverseInstance : Prop :=
  ∀ (K A : Type 0) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type 0)
    (positive : _root_.Module.Basis JPlus K (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis JMinus K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (positive i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (negative i : A) ∈ F.1 p)
    (r s : _root_.Nat),
    ∀ givenRepresentative : representativeFamilyType
      (decoratedSet K A F JPlus JMinus positive negative plusHomogeneous minusHomogeneous r s),
    isBasis K (homOperations K A F (r, s))
      (decoratedSet K A F JPlus JMinus positive negative plusHomogeneous minusHomogeneous r s
        givenRepresentative)
let G := _root_.Equiv.Perm (_root_.Fin 3)
let A := _root_.MonoidAlgebra _root_.Complex G
let data := _root_.ComplexS3GroupAlgebraData
let basis : _root_.Module.Basis G _root_.Complex A := data.2.1
let u : G := data.1.2.1
let v : G := data.1.2.2.1
let h : G := data.1.2.2.2
let a : A := data.2.2.1.1
let trace : _root_.LinearMap (_root_.RingHom.id _root_.Complex) A _root_.Complex := data.2.2.2.1.1
let star : _root_.Module.End _root_.Complex A :=
  _root_.LinearEquiv.toLinearMap data.2.2.2.2.1.1
let grading : _root_.ZMod 2 → _root_.Submodule _root_.Complex A := data.2.2.2.2.2.1
(∃ (F : _root_.SymmetricInvolutiveFrobeniusData _root_.Complex A)
    (hF : F.1 = grading ∧ F.2.1 = trace ∧ F.2.2.1 = star)
    (positive : _root_.Module.Basis (_root_.Fin 5) _root_.Complex
      (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis (_root_.Fin 1) _root_.Complex
      (_root_.Module.End.eigenspace F.2.2.1 (-1))),
  _root_.Set.range (fun i => (positive i : A)) = {basis 1, basis u, basis v, a, basis h + basis h⁻¹} ∧
  _root_.Set.range (fun i => (negative i : A)) = {basis h - basis h⁻¹} ∧
  (let degreeZero : F.1 0 = ⊤ :=
    _root_.Eq.trans (_root_.congrFun hF.1 (0 : _root_.ZMod 2)) data.2.2.2.2.2.2.1
  let allEven (x : A) : x ∈ F.1 0 :=
    _root_.Eq.mpr (_root_.congrArg (fun S : _root_.Submodule _root_.Complex A => x ∈ S) degreeZero)
      _root_.Submodule.mem_top
  let H := homOperations _root_.Complex A F (1, 1)
  let choicesD := decoratedSet _root_.Complex A F (_root_.Fin 5) (_root_.Fin 1) positive negative
    (fun i => ⟨0, allEven (positive i : A)⟩)
    (fun i => ⟨0, allEven (negative i : A)⟩) 1 1
  ∃ givenRepresentative : representativeFamilyType choicesD,
    let D := choicesD givenRepresentative
    H.2.1 ∈ D ∧ ¬ independent _root_.Complex H D ∧ ¬ isBasis _root_.Complex H D)) ∧
¬ smallUniverseInstance
