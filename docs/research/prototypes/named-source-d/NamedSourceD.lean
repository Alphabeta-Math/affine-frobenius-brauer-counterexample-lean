import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Multiset.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import BrauerCounterexample.AffineFrobeniusBrauerPresentation

/-!
SOURCE-ONLY FALLBACK PROTOTYPE: not compiled, installed, or native proof credit.
Named definitions factor the current D program and its actual P-derived carrier.
No renderer equation, zero member, faithfulness, or basis failure is assumed.
-/

universe u v w x z
namespace NamedSourceD

abbrev Endpoint (r s : Nat) := Fin (r+s)
abbrev Matching (r s : Nat) := {p : Equiv.Perm (Endpoint r s) //
  Function.Involutive p ∧ ∀ i, p i ≠ i}
abbrev StringOf (r s : Nat) (m : Matching r s) :=
  {i : Endpoint r s // i < m.1 i}

def component (r s : Nat) (m : Matching r s) (i : Endpoint r s) : StringOf r s m :=
  ⟨min i (m.1 i), by
    rcases lt_or_gt_of_ne (Ne.symm (m.2.2 i)) with h | h
    · rw [min_eq_left (le_of_lt h)]; exact h
    · rw [min_eq_right (le_of_lt h), m.2.1 i]; exact h⟩

def bottom (r s : Nat) (m : Matching r s) : List (Endpoint r s) :=
  (List.finRange r).map (fun i => (component r s m (Fin.castAdd s i)).1)
def top (r s : Nat) (m : Matching r s) : List (Endpoint r s) :=
  (List.finRange s).map (fun i => (component r s m (Fin.natAdd r i)).1)
abbrev Move (r s : Nat) := (Endpoint r s × Endpoint r s) ⊕ Endpoint r s ⊕ Endpoint r s
abbrev Tile (r s : Nat) := List (Endpoint r s) × List (Endpoint r s) × Move r s

def inputWires (r s : Nat) : Move r s → List (Endpoint r s)
  | .inl (a,b) => [a,b]
  | .inr (.inl a) => [a,a]
  | .inr (.inr _) => []
def outputWires (r s : Nat) : Move r s → List (Endpoint r s)
  | .inl (a,b) => [b,a]
  | .inr (.inl _) => []
  | .inr (.inr a) => [a,a]
def beforeTile (r s : Nat) (tile : Tile r s) : List (Endpoint r s) :=
  (tile.1 ++ inputWires r s tile.2.2) ++ tile.2.1
def afterTile (r s : Nat) (tile : Tile r s) : List (Endpoint r s) :=
  (tile.1 ++ outputWires r s tile.2.2) ++ tile.2.1

def connects (r s : Nat) (first last : List (Endpoint r s)) (word : List (Tile r s)) : Prop :=
  (List.rec (motive := fun _ => List (Endpoint r s) → Prop)
    (fun here => here = last)
    (fun tile _ rest here => here = beforeTile r s tile ∧ rest (afterTile r s tile)) word) first

def bendOn (r s : Nat) (a : Endpoint r s) (tile : Tile r s) : Prop :=
  match tile.2.2 with
  | .inl _ => False
  | .inr (.inl b) => b=a
  | .inr (.inr b) => b=a

def crossingOf (r s : Nat) (a b : Endpoint r s) (tile : Tile r s) : Prop :=
  match tile.2.2 with
  | .inl (x,y) => (x=a ∧ y=b) ∨ (x=b ∧ y=a)
  | .inr _ => False

def allowedTile (r s : Nat) (m : Matching r s) (tile : Tile r s) : Prop :=
  match tile.2.2 with
  | .inl (a,b) => a≠b
  | .inr (.inl a) => a < m.1 a ∧ a.val < r ∧ (m.1 a).val < r
  | .inr (.inr a) => a < m.1 a ∧ r ≤ a.val ∧ r ≤ (m.1 a).val

noncomputable def NormalWord (r s : Nat) (m : Matching r s) (word : List (Tile r s)) : Prop := by
  classical
  exact (∀ tile ∈ word, allowedTile r s m tile) ∧
    (∀ a : Endpoint r s, (word.filter (fun tile => decide (bendOn r s a tile))).length ≤ 1) ∧
    (∀ a b : Endpoint r s, (word.filter (fun tile => decide (crossingOf r s a b tile))).length ≤ 1)

abbrev Label (JPlus : Type w) (JMinus : Type x) := JPlus ⊕ JMinus
abbrev Mark (JPlus : Type w) (JMinus : Type x) := Label JPlus JMinus × Nat
abbrev Bubble (JPlus : Type w) (JMinus : Type x) :=
  {mark : Mark JPlus JMinus // match mark.1 with | .inl _ => Even mark.2 | .inr _ => Odd mark.2}

def isCup (r s : Nat) (tile : Tile r s) : Prop :=
  match tile.2.2 with | .inr (.inr _) => True | _ => False
def isCap (r s : Nat) (tile : Tile r s) : Prop :=
  match tile.2.2 with | .inr (.inl _) => True | _ => False

def InBand (r s : Nat) (lower upper : List (Tile r s)) : Prop :=
  ∀ cupTile ∈ lower ++ upper, ∀ capTile ∈ lower ++ upper,
    isCup r s cupTile → isCap r s capTile →
    (cupTile ∈ lower ∧ capTile ∈ upper) ∨ (cupTile ∈ upper ∧ capTile ∈ lower)

abbrev Representative (r s : Nat) (m : Matching r s) :=
  {word : List (Tile r s) // connects r s (bottom r s m) (top r s m) word ∧ NormalWord r s m word}
abbrev Family (r s : Nat) := (m : Matching r s) → Representative r s m
abbrev Cut (r s : Nat) (m : Matching r s) (rep : Representative r s m) :=
  Σ middle : List (Endpoint r s), {halves : List (Tile r s) × List (Tile r s) //
    rep.1 = halves.1 ++ halves.2 ∧ connects r s (bottom r s m) middle halves.1 ∧
      connects r s middle (top r s m) halves.2}
def Fits (r s : Nat) (JPlus : Type w) (JMinus : Type x)
    (m : Matching r s) (rep : Representative r s m) (cut : Cut r s m rep)
    (bubbles : List (Bubble JPlus JMinus)) : Prop :=
  bubbles ≠ [] → InBand r s cut.2.1.1 cut.2.1.2
abbrev Decorations (r s : Nat) (JPlus : Type w) (JMinus : Type x)
    (m : Matching r s) (rep : Representative r s m) :=
  Σ marks : StringOf r s m → Mark JPlus JMinus, Σ bubbles : List (Bubble JPlus JMinus),
    {cut : Cut r s m rep // Fits r s JPlus JMinus m rep cut bubbles}
def atCut (r s : Nat) (JPlus : Type w) (JMinus : Type x)
    (m : Matching r s) (rep : Representative r s m)
    (marks : StringOf r s m → Mark JPlus JMinus) (bubbles : List (Bubble JPlus JMinus))
    (cut : Cut r s m rep) (fits : Fits r s JPlus JMinus m rep cut bubbles) :
    Decorations r s JPlus JMinus m rep := ⟨marks,bubbles,cut,fits⟩
def withoutBubbles (r s : Nat) (JPlus : Type w) (JMinus : Type x)
    (m : Matching r s) (rep : Representative r s m)
    (marks : StringOf r s m → Mark JPlus JMinus) : Decorations r s JPlus JMinus m rep :=
  let lastCut : Cut r s m rep :=
    ⟨top r s m, (rep.1,[]), (List.append_nil rep.1).symm, rep.2.1,rfl⟩
  atCut r s JPlus JMinus m rep marks [] lastCut (fun h => False.elim (h rfl))
abbrev Diagram (r s : Nat) (JPlus : Type w) (JMinus : Type x) (representative : Family r s) :=
  Σ m : Matching r s, Decorations r s JPlus JMinus m (representative m)

noncomputable def renderIn (r s : Nat) (JPlus : Type w) (JMinus : Type x)
    {A : Type v} (labelValue : Label JPlus JMinus → A)
    {H : Nat × Nat → Type z}
    (identity : ∀ n : Nat, H (n,n)) (cup : H (0,2)) (cap : H (2,0))
    (cross : H (2,2)) (dot : H (1,1)) (token : A → H (1,1))
    (stack : ∀ {a b c : Nat}, H (a,b) → H (b,c) → H (a,c))
    (tensor : ∀ {a b c d : Nat}, H (a,b) → H (c,d) → H (a+c,b+d))
    (representative : Family r s) (d : Diagram r s JPlus JMinus representative) : H (r,s) :=
  let Endpoint := NamedSourceD.Endpoint r s
  let Tile := NamedSourceD.Tile r s
  let Mark := NamedSourceD.Mark JPlus JMinus
  let Bubble := NamedSourceD.Bubble JPlus JMinus
  let beforeTile := NamedSourceD.beforeTile r s
  let afterTile := NamedSourceD.afterTile r s
  let connects := NamedSourceD.connects r s
  let component := NamedSourceD.component r s
  let bottom := NamedSourceD.bottom r s
  let top := NamedSourceD.top r s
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

-- This is the actual existing source quotient, not an interpretation/model.
noncomputable def NativeHom (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (b : Nat × Nat) : Type _ :=
  type_of% ((_root_.AffineFrobeniusBrauerPresentation K A F).1
    (.inr (.inl (.inl b))) (fun i => Fin.elim0 i))

noncomputable def nativeIdentity (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (n : Nat) : NativeHom K A F (n,n) :=
  (_root_.AffineFrobeniusBrauerPresentation K A F).1
    (.inl (.inl n)) (fun i => Fin.elim0 i)

noncomputable def nativeCup (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)  : NativeHom K A F (0,2) :=
  (_root_.AffineFrobeniusBrauerPresentation K A F).1
    (.inl (.inr (.inl 0))) (fun i => Fin.elim0 i)

noncomputable def nativeCap (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)  : NativeHom K A F (2,0) :=
  (_root_.AffineFrobeniusBrauerPresentation K A F).1
    (.inl (.inr (.inl 1))) (fun i => Fin.elim0 i)

noncomputable def nativeCross (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)  : NativeHom K A F (2,2) :=
  (_root_.AffineFrobeniusBrauerPresentation K A F).1
    (.inl (.inr (.inl 2))) (fun i => Fin.elim0 i)

noncomputable def nativeDot (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)  : NativeHom K A F (1,1) :=
  (_root_.AffineFrobeniusBrauerPresentation K A F).1
    (.inl (.inr (.inl 3))) (fun i => Fin.elim0 i)

noncomputable def nativeToken (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (a : A) : NativeHom K A F (1,1) :=
  (_root_.AffineFrobeniusBrauerPresentation K A F).1
    (.inl (.inr (.inr a))) (fun i => Fin.elim0 i)

noncomputable def nativeStack (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    {a b c : Nat} (lower : NativeHom K A F (a,b)) (upper : NativeHom K A F (b,c)) :
    NativeHom K A F (a,c) :=
  (_root_.AffineFrobeniusBrauerPresentation K A F).1 (.inr (.inr (.inl (a,b,c))))
    (fun i => Fin.cases lower (fun j => Fin.cases upper (fun k => Fin.elim0 k) j) i)
noncomputable def nativeTensor (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    {a b c d : Nat} (left : NativeHom K A F (a,b)) (right : NativeHom K A F (c,d)) :
    NativeHom K A F (a+c,b+d) :=
  (_root_.AffineFrobeniusBrauerPresentation K A F).1 (.inr (.inr (.inr ((a,b),(c,d)))))
    (fun i => Fin.cases left (fun j => Fin.cases right (fun k => Fin.elim0 k) j) i)

noncomputable def eigenLabelValue (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (JPlus : Type w) (JMinus : Type x)
    (BPlus : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
    (BMinus : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1))) :
    Label JPlus JMinus → A :=
  fun | .inl i => (BPlus i : A) | .inr i => (BMinus i : A)

noncomputable def evaluate (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (JPlus : Type w) (JMinus : Type x)
    (BPlus : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
    (BMinus : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1)))
    (r s : Nat) (family : Family r s) : Diagram r s JPlus JMinus family → NativeHom K A F (r,s) :=
  renderIn r s JPlus JMinus (eigenLabelValue K A F JPlus JMinus BPlus BMinus)
    (nativeIdentity K A F) (nativeCup K A F) (nativeCap K A F)
    (nativeCross K A F) (nativeDot K A F) (nativeToken K A F)
    (@nativeStack K A _ _ _ F) (@nativeTensor K A _ _ _ F) family

-- Three data fields and the SAME five certificates as the existing D signature.
structure Output (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (JPlus : Type w) (JMinus : Type x)
    (BPlus : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
    (BMinus : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1)))
    (r s : Nat) (given : Family r s) where
  family : Family r s
  render : Diagram r s JPlus JMinus family → NativeHom K A F (r,s)
  image : Set (NativeHom K A F (r,s))
  correct : ∀ d, render d = evaluate K A F JPlus JMinus BPlus BMinus r s family d
  range : ∀ f, f ∈ image ↔ ∃ d, render d=f
  atCutMember : ∀ (m : Matching r s) (marks : StringOf r s m → Mark JPlus JMinus)
    (bubbles : List (Bubble JPlus JMinus)) (cut : Cut r s m (family m))
    (fits : Fits r s JPlus JMinus m (family m) cut bubbles),
    render ⟨m,atCut r s JPlus JMinus m (family m) marks bubbles cut fits⟩ ∈ image
  emptyMember : ∀ (m : Matching r s) (marks : StringOf r s m → Mark JPlus JMinus),
    render ⟨m,withoutBubbles r s JPlus JMinus m (family m) marks⟩ ∈ image
  same : family=given

noncomputable def make (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (JPlus : Type w) (JMinus : Type x)
    (BPlus : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
    (BMinus : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1)))
    (_plusHomogeneous : ∀ i : JPlus, ∃ p : ZMod 2, (BPlus i : A) ∈ F.1 p)
    (_minusHomogeneous : ∀ i : JMinus, ∃ p : ZMod 2, (BMinus i : A) ∈ F.1 p)
    (r s : Nat) (given : Family r s) : Output K A F JPlus JMinus BPlus BMinus r s given :=
  let render := evaluate K A F JPlus JMinus BPlus BMinus r s given
  let image := Set.range render
  { family := given
    render := render
    image := image
    correct := fun _ => rfl
    range := fun _ => Iff.rfl
    atCutMember := fun m marks bubbles cut fits =>
      ⟨⟨m,atCut r s JPlus JMinus m (given m) marks bubbles cut fits⟩,rfl⟩
    emptyMember := fun m marks =>
      ⟨⟨m,withoutBubbles r s JPlus JMinus m (given m) marks⟩,rfl⟩
    same := rfl }

end NamedSourceD

#print axioms NamedSourceD.make
