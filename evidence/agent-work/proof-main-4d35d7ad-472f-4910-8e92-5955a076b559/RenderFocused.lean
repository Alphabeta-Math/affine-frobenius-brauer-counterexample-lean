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

private def representativeFamilyType {I : Type} {Output : I → Type}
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

run_cmd IO.FS.writeFile "stage.txt" "private theorem native_word_empty"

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

end ThroughStringWitness
namespace ThroughStringWitness
open AffineFrobeniusBrauerPresentation

private structure VerticalLaws {K A : Type} {H : Nat × Nat → Type}
    (op : DiagramOperations K A H) : Prop where
  unit_stack (f : H (0, 0)) : op.stack (op.identity 0) f = f
  stack_identity (f : H (1, 1)) : op.stack f (op.identity 1) = f
  identity_tensor (f : H (1, 1)) : op.tensor (a := 0) (b := 0) (op.identity 0) f = f
  tensor_unit (f : H (0, 0)) : op.tensor (c := 0) (d := 0) f (op.identity 0) = f
  tensor_identity (f : H (1, 1)) : op.tensor (c := 0) (d := 0) f (op.identity 0) = f
  tensor_zero (f : H (1, 1)) : op.tensor (c := 0) (d := 0) f (op.zero (0, 0)) = op.zero (1, 1)

private noncomputable def verticalOperations (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) :
    let apply := (_root_.AffineFrobeniusBrauerPresentation K A F).1
    let zeroAt (b : Nat × Nat) := apply (.inr (.inl (.inl b))) (fun j => Fin.elim0 j)
    let Hom : Nat × Nat → Type _ := fun b => type_of% (zeroAt b)
    DiagramOperations K A Hom := by
  intro apply zeroAt Hom
  let identity (n : Nat) : Hom (n, n) :=
    apply (.inl (.inl n)) (fun j => Fin.elim0 j)
  let cup : Hom (0, 2) :=
    apply (.inl (.inr (.inl 0))) (fun j => Fin.elim0 j)
  let cap : Hom (2, 0) :=
    apply (.inl (.inr (.inl 1))) (fun j => Fin.elim0 j)
  let cross : Hom (2, 2) :=
    apply (.inl (.inr (.inl 2))) (fun j => Fin.elim0 j)
  let dot : Hom (1, 1) :=
    apply (.inl (.inr (.inl 3))) (fun j => Fin.elim0 j)
  let token (a : A) : Hom (1, 1) :=
    apply (.inl (.inr (.inr a))) (fun j => Fin.elim0 j)
  let addAt {b : Nat × Nat} (f g : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inr (.inl b)))))
      (Fin.cases f (Fin.cases g (fun j => Fin.elim0 j)))
  let scaleAt {b : Nat × Nat} (k : K) (f : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inl (b, k))))) (Fin.cases f (fun j => Fin.elim0 j))
  let odd {b : Nat × Nat} (f : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inr (.inr b))))) (Fin.cases f (fun j => Fin.elim0 j))
  let stack {a b c : Nat} (lower : Hom (a, b)) (upper : Hom (b, c)) : Hom (a, c) :=
    apply (.inr (.inr (.inl (a, b, c))))
      (Fin.cases lower (Fin.cases upper (fun j => Fin.elim0 j)))
  let tensor {a b c d : Nat} (left : Hom (a, b)) (right : Hom (c, d)) : Hom (a + c, b + d) :=
    apply (.inr (.inr (.inr ((a, b), (c, d)))))
      (Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)))
  exact
    { identity := identity
      cup := cup
      cap := cap
      cross := cross
      dot := dot
      token := token
      zero := zeroAt
      scale := @scaleAt
      add := @addAt
      odd := @odd
      stack := @stack
      tensor := @tensor }


end ThroughStringWitness

namespace ThroughStringWitness
open AffineFrobeniusBrauerPresentation

run_cmd IO.FS.writeFile "stage.txt" "private theorem reduce_vertical_composite"

private theorem reduce_vertical_composite {K A : Type} {H : Nat × Nat → Type}
    (op : DiagramOperations K A H) (laws : VerticalLaws op)
    (label : A) (bubble : H (0, 0))
    (interchange :
      op.stack (a := 1) (b := 1) (c := 1)
        (op.tensor (a := 1) (b := 1) (c := 0) (d := 0) (op.token label) (op.identity 0))
        (op.tensor (a := 1) (b := 1) (c := 0) (d := 0) (op.identity 1) bubble) =
      op.tensor (a := 1) (b := 1) (c := 0) (d := 0)
        (op.stack (op.token label) (op.identity 1))
        (op.stack (op.identity 0) bubble)) :
    let I := op.identity
    let S := op.stack (a := 1) (b := 1) (c := 1)
    let T := op.tensor (a := 1) (b := 1) (c := 0) (d := 0)
    let L := op.tensor (a := 0) (b := 0) (c := 1) (d := 1)
    let U := op.tensor (a := 0) (b := 0) (c := 0) (d := 0)
    S (S (S (S (L (I 0) (S (op.token label) (I 1))) (I 1))
      (T (I 1) (U bubble (I 0)))) (I 1)) (L (I 0) (I 1)) =
      T (op.token label) bubble := by
  dsimp only
  rw [laws.identity_tensor (op.stack (op.token label) (op.identity 1)),
    laws.identity_tensor (op.identity 1), laws.stack_identity, laws.stack_identity,
    laws.stack_identity, laws.tensor_unit, laws.stack_identity]
  rw [laws.tensor_identity, laws.stack_identity, laws.unit_stack] at interchange
  exact interchange

end ThroughStringWitness
namespace ThroughStringWitness
open AffineFrobeniusBrauerPresentation

-- Use the presentation and rendering certificates through their types.
attribute [local irreducible] _root_.AffineFrobeniusBrauerPresentation
  _root_.RightTokenClosure _root_.DecoratedBrauerMatchingSet

private def diagramType {I : Type} {P : I → Prop} (_ : (i : I) → P i) : Type := I

private def bubbleType {B : Type} {P : List B → Prop} (_ : (bs : List B) → P bs) : Type := B

private def premiseType {P : Prop} {Q : P → Prop} (_ : (p : P) → Q p) : Prop := P

run_cmd IO.FS.writeFile "stage.txt" "private theorem decorated_vertical"

set_option maxHeartbeats 450000 in
private theorem decorated_vertical
    (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (purelyEven : F.1 1 = ⊥)
    (laws : VerticalLaws (verticalOperations K A F))
    (JPlus JMinus : Type)
    (positive : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
    (negative : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1)))
    (hPlus : ∀ i : JPlus, ∃ p : ZMod 2, (positive i : A) ∈ F.1 p)
    (hMinus : ∀ i : JMinus, ∃ p : ZMod 2, (negative i : A) ∈ F.1 p)
    (a : A) (iOne iA : JPlus) (oneLabel : (positive iOne : A) = 1)
    (bubbleLabel : (positive iA : A) = a) (evenZero : Even (0 : Nat)) :
    let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
    let apply := presentation.1
    let Hom : Nat × Nat → Type := fun boundary =>
      type_of% (apply (.inr (.inl (.inl boundary))) (fun j => Fin.elim0 j))
    let R := _root_.RightTokenClosure K A F purelyEven
    let b : Hom (0, 0) := R.1 0 a
    let tokenOne : Hom (1, 1) := apply (.inl (.inr (.inr 1))) (fun j => Fin.elim0 j)
    let tensorOnUnit (left : Hom (1, 1)) (right : Hom (0, 0)) : Hom (1, 1) :=
      apply (.inr (.inr (.inr ((1, 1), (0, 0)))))
        (Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)))
    let f := tensorOnUnit tokenOne b
    let isMember (H : Type) (D : Set H) (z : H) : Prop := z ∈ D
    let constructD := _root_.DecoratedBrauerMatchingSet K A F JPlus JMinus
      positive negative hPlus hMinus 1 1
    ∀ givenRepresentative : representativeFamilyType constructD,
      let D := constructD givenRepresentative
      isMember (Hom (1, 1)) D.2.2.1 f := by
  run_tac liftM (IO.FS.writeFile "proof-stage.txt" "intro presentation")
  intro presentation apply Hom R b tokenOne tensorOnUnit f isMember constructD givenRepresentative D
  run_tac liftM (IO.FS.writeFile "proof-stage.txt" "let op")
  let op : DiagramOperations K A Hom := verticalOperations K A F
  run_tac liftM (IO.FS.writeFile "proof-stage.txt" "let cert")
  let cert := D.2.2.2
  run_tac liftM (IO.FS.writeFile "proof-stage.txt" "let m")
  let m := throughMatching
  run_tac liftM (IO.FS.writeFile "proof-stage.txt" "let marks")
  let marks : StringOf m → (JPlus ⊕ JMinus) × Nat := fun _ => (.inl iOne, 0)
  run_tac liftM (IO.FS.writeFile "proof-stage.txt" "let bubble")
  let bubble : bubbleType (cert.2.2.1 m marks) := ⟨(.inl iA, 0), evenZero⟩
  -- Step 2. The fixed complete family has an empty word at this matching.
  -- Use the actual D certificate to introduce the cut at its one live wire.
  run_tac liftM (IO.FS.writeFile "proof-stage.txt" "have emptyWord")
  have emptyWord := native_word_empty K A F JPlus JMinus positive negative hPlus hMinus D.1 m
  run_tac liftM (IO.FS.writeFile "proof-stage.txt" "let admittedAtCut")
  let admittedAtCut := cert.2.2.1 m marks [bubble]
  run_tac liftM (IO.FS.writeFile "proof-stage.txt" "let cut")
  let cut : diagramType admittedAtCut :=
    ⟨[0], ([], []), emptyWord, bottom_eq m, (top_eq m).symm⟩
  run_tac liftM (IO.FS.writeFile "proof-stage.txt" "have fits")
  have fits : premiseType (admittedAtCut cut) := by
    intro _ cupTile hc
    exact (List.not_mem_nil hc).elim
  run_tac liftM (IO.FS.writeFile "proof-stage.txt" "let d")
  let d : diagramType cert.1 := ⟨m, marks, [bubble], cut, fits⟩
  run_tac liftM (IO.FS.writeFile "proof-stage.txt" "have member")
  have member := admittedAtCut cut fits
  run_tac liftM (IO.FS.writeFile "proof-stage.txt" "have singleton")
  have singleton : (Multiset.ofList d.2.2.1).toList = [bubble] :=
    (congrArg Multiset.toList (Multiset.coe_singleton bubble)).trans
      (Multiset.toList_singleton bubble)
  run_tac liftM (IO.FS.writeFile "proof-stage.txt" "have rendered")
  have rendered := cert.1 d
  -- The evaluator contains the singleton order under local lets and
  -- dependent boundary transports. Apply congrArg at that one subterm.
  run_tac liftM (IO.FS.writeFile "proof-stage.txt" "run_tac do")
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let evaluation ← Lean.Elab.Tactic.getFVarId (Lean.mkIdent `rendered)
    let order ← Lean.Elab.Tactic.getFVarId (Lean.mkIdent `singleton)
    goal.withContext do
      let some (_, _, rhs) := (← Lean.Meta.whnf (← evaluation.getType)).eq?
        | throwError "expected the native renderer equation"
      let some (listType, before, _) := (← order.getType).eq?
        | throwError "expected the singleton order equation"
      let rhs ← Lean.Meta.withReducible (Lean.Meta.whnf rhs)
      let rhs ← Lean.Meta.zetaReduce rhs (zetaDelta := false)
      let some ordered := rhs.find? (fun e => e.isAppOfArity ``Multiset.toList 2 && !e.hasLooseBVars)
        | throwError "the native renderer has no exposed bubble order"
      unless ← Lean.Meta.isDefEq ordered before do
        throwError "the native renderer orders a different bubble list"
      let renderWithOrder ← Lean.Meta.withLocalDeclD `orderedBubbles listType fun orderVar => do
        let body := Lean.Expr.replace (fun e => if e == ordered then some orderVar else none) rhs
        Lean.Meta.mkLambdaFVars #[orderVar] body
      let update ← Lean.Meta.mkCongrArg renderWithOrder (Lean.mkFVar order)
      let proof ← Lean.Meta.mkEqTrans (Lean.mkFVar evaluation) update
      let (_, next) ← (← goal.assert `renderedSingleton (← Lean.Meta.inferType proof) proof).intro1P
      Lean.Elab.Tactic.replaceMainGoal [next]
  let stack {x y z : Nat} (lower : Hom (x, y)) (upper : Hom (y, z)) : Hom (x, z) :=
    apply (.inr (.inr (.inl (x, y, z))))
      (Fin.cases lower (Fin.cases upper (fun j => Fin.elim0 j)))
  let tensor {x y z w : Nat} (left : Hom (x, y)) (right : Hom (z, w)) : Hom (x + z, y + w) :=
    apply (.inr (.inr (.inr ((x, y), (z, w)))))
      (Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)))
  run_tac liftM (IO.FS.writeFile "proof-stage.txt" "let I")
  let I (n : Nat) : Hom (n, n) := apply (.inl (.inl n)) (fun j => Fin.elim0 j)
  let token (label : A) : Hom (1, 1) := apply (.inl (.inr (.inr label))) (fun j => Fin.elim0 j)
  let cup : Hom (0, 2) := apply (.inl (.inr (.inl 0))) (fun j => Fin.elim0 j)
  let cap : Hom (2, 0) := apply (.inl (.inr (.inl 1))) (fun j => Fin.elim0 j)
  let S := @stack 1 1 1
  let T := tensorOnUnit
  let L := @tensor 0 0 1 1
  let U := @tensor 0 0 0 0
  let mark := fun i : JPlus => S (token (positive i : A)) (I 1)
  let closureDrawing (label : A) : Hom (0, 0) :=
    stack (stack cup (@tensor 1 1 1 1 (I 1) (S (token label) (I 1)))) cap
  let closure := closureDrawing (positive iA : A)
  let expected : Hom (1, 1) :=
    S (S (S (S (L (I 0) (mark iOne)) (I 1))
      (T (I 1) (U closure (I 0)))) (I 1)) (L (I 0) (I 1))
  have renderedFlat : @Eq (Hom (1, 1)) (D.2.1 d) expected := by
    refine renderedSingleton.trans ?_
    -- Compare the two indexed expressions with a symbolic presentation
    -- operation, then specialize the resulting reflexivity proof.
    run_tac do
      let goal ← Lean.Elab.Tactic.getMainGoal
      let applied ← Lean.Elab.Tactic.getFVarId (Lean.mkIdent `apply)
      let presenter ← Lean.Elab.Tactic.getFVarId (Lean.mkIdent `presentation)
      let localOperations ← #[
          `expected, `S, `T, `L, `U, `I, `mark, `closure, `closureDrawing,
          `stack, `tensor, `token, `cup, `cap, `tensorOnUnit].mapM
        (fun n => Lean.Elab.Tactic.getFVarId (Lean.mkIdent n))
      let proof ← goal.withContext do
        let some (_, lhs, rhs) := (← Lean.instantiateMVars (← goal.getType)).eq?
          | throwError "expected the renderer comparison"
        let lhs := lhs.headBeta
        let nativeApply := Lean.mkFVar applied
        let some supplied ← applied.getValue? (allowNondep := true)
          | throwError "expected the local presentation decoder"
        let some source ← presenter.getValue? (allowNondep := true)
          | throwError "expected the local presentation"
        let nativeProjection := (supplied.replaceFVarId presenter source).consumeMData
        let rhs ← Lean.Meta.transform rhs (pre := fun e => do
          let .fvar id := e.getAppFn | return .continue
          if !localOperations.contains id then return .continue
          let some val ← id.getValue? (allowNondep := true) | return .continue
          return .visit (val.beta e.getAppArgs))
        let abstraction ← Lean.Meta.withLocalDeclD `renderOperation
            (← applied.getType) fun abstractApply => do
          let isNativeApply (e : Lean.Expr) : Bool :=
            let e := e.consumeMData
            e == nativeProjection ||
            match e with
            | .proj name 0 input =>
                name == ``Sigma && input.consumeMData.isAppOf ``AffineFrobeniusBrauerPresentation
            | _ =>
                e.isAppOfArity ``Sigma.fst 3 &&
                  e.getAppArgs[2]!.consumeMData.isAppOf ``AffineFrobeniusBrauerPresentation
          let substitute := Lean.Expr.replace (fun e =>
            if e == nativeApply || isNativeApply e then
              some abstractApply else none)
          let drawn := substitute lhs
          let target := substitute rhs
          unless ← Lean.Meta.withReducible (Lean.Meta.isDefEq drawn target) do
            liftM (IO.FS.writeFile "symbolic-drawn5.txt" (toString (← Lean.Meta.ppExpr drawn)))
            liftM (IO.FS.writeFile "symbolic-target5.txt" (toString (← Lean.Meta.ppExpr target)))
            throwError "the two symbolic renderer expressions differ"
          Lean.Meta.mkLambdaFVars #[abstractApply] (← Lean.Meta.mkEqRefl target)
        pure (Lean.mkApp abstraction nativeApply)
      Lean.Elab.Tactic.closeMainGoal `renderComparison proof
  run_tac liftM (IO.FS.writeFile "proof-stage.txt" "have rightClosure")
  fail "end of focused comparison diagnostic"

end ThroughStringWitness
