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

private def equation {T : (Nat × Nat) → Type*} {b : Nat × Nat} (f g : T b) :
    Σ b : Nat × Nat, T b × T b := ⟨b, f, g⟩

private theorem memberAt {B Arg : Type*} {T : B → Type*}
    {rules : List (Set (Σ b : B, T b × T b))}
    {i : Nat} {family : Arg → Σ b : B, T b × T b}
    (h : rules[i]? = some (Set.range family)) (arg : Arg) :
    family arg ∈ {e | ∃ rule ∈ rules, e ∈ rule} := by
  obtain ⟨hi, hIndex⟩ := List.getElem?_eq_some_iff.mp h
  exact RuleProjection.mem_rule rules i hi family hIndex arg

-- Only the four unit laws and right tensor-zero are needed for steps 2–3.
private structure VerticalFamilies {K A : Type} {Raw : Nat × Nat → Type}
    (raw : DiagramOperations K A Raw)
    (rules : List (Set (Σ b : Nat × Nat, Raw b × Raw b))) : Prop where
  ruleIdentityStack : rules[14]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨a, _b⟩, f⟩ => equation (raw.stack (raw.identity a) f)
          f))
  ruleStackIdentity : rules[15]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨_a, b⟩, f⟩ => equation (raw.stack f (raw.identity b))
          f))
  ruleIdentityTensor : rules[18]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨a, b⟩, f⟩ => equation (shift (Nat.zero_add a) (Nat.zero_add b) (raw.tensor (raw.identity 0) f))
          f))
  ruleTensorIdentity : rules[19]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨_a, _b⟩, f⟩ => equation (raw.tensor f (raw.identity 0))
          f))
  ruleTensorZero : rules[29]? = some (Set.range
    (fun (args : Σ a b c d : Nat, Raw (a, b)) =>
      match args with
      | ⟨a, b, c, d, f⟩ => equation (raw.tensor f (raw.zero (c, d)))
          (raw.zero (a + c, b + d))))

private theorem verticalLaws_of_families {K A : Type} {Raw H : Nat × Nat → Type}
    {raw : DiagramOperations K A Raw} {hom : DiagramOperations K A H}
    {diagram : ∀ {b}, Raw b → H b} {rules : List (Set (Σ b : Nat × Nat, Raw b × Raw b))}
    (P : RuleProjection raw hom diagram {e | ∃ family ∈ rules, e ∈ family})
    (checks : VerticalFamilies raw rules) : VerticalLaws hom := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact P.identity_stack 0 0 (fun f => memberAt checks.ruleIdentityStack ⟨(0, 0), f⟩)
  · exact P.stack_identity 1 1 (fun f => memberAt checks.ruleStackIdentity ⟨(1, 1), f⟩)
  · intro f
    exact P.identity_tensor 1 1 (fun g => memberAt checks.ruleIdentityTensor ⟨(1, 1), g⟩) f
  · exact P.tensor_identity 0 0 (fun f => memberAt checks.ruleTensorIdentity ⟨(0, 0), f⟩)
  · exact P.tensor_identity 1 1 (fun f => memberAt checks.ruleTensorIdentity ⟨(1, 1), f⟩)
  · exact P.tensor_zero 1 1 0 0 (fun f => memberAt checks.ruleTensorZero ⟨1, 1, 0, 0, f⟩)

private theorem verticalLaws_from_certificates :
∀ (K : Type) (A : Type) [Field K] [Ring A] [Algebra K A],
  let Boundary := Nat × Nat
  let GeneratingArrow := Nat ⊕ Fin 4 ⊕ A
  let LinearOperation := Boundary ⊕ (Boundary × K) ⊕ Boundary ⊕ Boundary
  let GluingOperation := (Nat × Nat × Nat) ⊕ (Boundary × Boundary)
  let Operation := GeneratingArrow ⊕ LinearOperation ⊕ GluingOperation
  let shape : Operation → Boundary × List Boundary := fun
    | .inl (.inl n) => ((n, n), [])
    | .inl (.inr (.inl i)) =>
      (if i = 0 then (0, 2) else if i = 1 then (2, 0) else if i = 2 then (2, 2) else (1, 1), [])
    | .inl (.inr (.inr _)) => ((1, 1), [])
    | .inr (.inl (.inl b)) => (b, [])
    | .inr (.inl (.inr (.inl (b, _)))) => (b, [b])
    | .inr (.inl (.inr (.inr (.inl b)))) => (b, [b, b])
    | .inr (.inl (.inr (.inr (.inr b)))) => (b, [b])
    | .inr (.inr (.inl (a, b, c))) => ((a, c), [(a, b), (b, c)])
    | .inr (.inr (.inr ((a, b), (c, d)))) => ((a + c, b + d), [(a, b), (c, d)])
  let Inputs (o : Operation) := Fin (List.length (shape o).2)
  let SortOf (o : Operation) (i : Inputs o) : Boundary := List.get (shape o).2 i
  let Tree := WType Inputs
  let inspect : Tree → Boundary × Prop := WType.elim (Boundary × Prop)
    (fun node => ((shape node.1).1, ∀ i, (node.2 i).1 = SortOf node.1 i ∧ (node.2 i).2))
  let Raw (b : Boundary) := {t : Tree // (inspect t).1 = b ∧ (inspect t).2}
  let make : ∀ o : Operation, (∀ i : Inputs o, Raw (SortOf o i)) → Raw (shape o).1 :=
    fun o xs => ⟨WType.mk o (fun i => (xs i).1), ⟨rfl, fun i => (xs i).2⟩⟩
  let Operations (H : Boundary → Type _) :=
    ∀ o : Operation, (∀ i : Inputs o, H (SortOf o i)) → H (shape o).1
  let identity {H : Boundary → Type _} (op : Operations H) (n : Nat) : H (n, n) :=
    op (.inl (.inl n)) (fun j => Fin.elim0 j)
  let cup {H : Boundary → Type _} (op : Operations H) : H (0, 2) :=
    op (.inl (.inr (.inl 0))) (fun j => Fin.elim0 j)
  let cap {H : Boundary → Type _} (op : Operations H) : H (2, 0) :=
    op (.inl (.inr (.inl 1))) (fun j => Fin.elim0 j)
  let cross {H : Boundary → Type _} (op : Operations H) : H (2, 2) :=
    op (.inl (.inr (.inl 2))) (fun j => Fin.elim0 j)
  let dot {H : Boundary → Type _} (op : Operations H) : H (1, 1) :=
    op (.inl (.inr (.inl 3))) (fun j => Fin.elim0 j)
  let token {H : Boundary → Type _} (op : Operations H) (a : A) : H (1, 1) :=
    op (.inl (.inr (.inr a))) (fun j => Fin.elim0 j)
  let zero {H : Boundary → Type _} (op : Operations H) (b : Boundary) : H b :=
    op (.inr (.inl (.inl b))) (fun j => Fin.elim0 j)
  let scale {H : Boundary → Type _} (op : Operations H) {b : Boundary} (k : K) (f : H b) : H b :=
    op (.inr (.inl (.inr (.inl (b, k))))) (Fin.cases f (fun j => Fin.elim0 j))
  let add {H : Boundary → Type _} (op : Operations H) {b : Boundary} (f g : H b) : H b :=
    op (.inr (.inl (.inr (.inr (.inl b))))) (Fin.cases f (Fin.cases g (fun j => Fin.elim0 j)))
  let odd {H : Boundary → Type _} (op : Operations H) {b : Boundary} (f : H b) : H b :=
    op (.inr (.inl (.inr (.inr (.inr b))))) (Fin.cases f (fun j => Fin.elim0 j))
  let stack {H : Boundary → Type _} (op : Operations H) {a b c : Nat}
      (lower : H (a, b)) (upper : H (b, c)) : H (a, c) :=
    op (.inr (.inr (.inl (a, b, c)))) (Fin.cases lower (Fin.cases upper (fun j => Fin.elim0 j)))
  let tensor {H : Boundary → Type _} (op : Operations H) {a b c d : Nat}
      (left : H (a, b)) (right : H (c, d)) : H (a + c, b + d) :=
    op (.inr (.inr (.inr ((a, b), (c, d))))) (Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)))
  let raw : DiagramOperations K A Raw :=
    { identity := @identity Raw make
      cup := @cup Raw make
      cap := @cap Raw make
      cross := @cross Raw make
      dot := @dot Raw make
      token := @token Raw make
      zero := @zero Raw make
      scale := @scale Raw make
      add := @add Raw make
      odd := @odd Raw make
      stack := @stack Raw make
      tensor := @tensor Raw make }
  let Equation (H : Boundary → Type _) := Σ b : Boundary, H b × H b
  ∀ {Hom : Boundary → Type _} (op : Operations Hom)
    {diagram : ∀ {b}, Raw b → Hom b} {rules : List (Set (Equation Raw))},
    (∀ (o : Operation) (x : ∀ i : Inputs o, Raw (SortOf o i)),
      op o (fun i => diagram (x i)) = diagram (make o x)) →
    (∀ e ∈ {e | ∃ family ∈ rules, e ∈ family}, diagram e.2.1 = diagram e.2.2) →
    (∀ (b : Boundary) (f : Hom b), ∃ t : Raw b, diagram t = f) →
    VerticalFamilies raw rules →
  let hom : DiagramOperations K A Hom :=
    { identity := @identity Hom op
      cup := @cup Hom op
      cap := @cap Hom op
      cross := @cross Hom op
      dot := @dot Hom op
      token := @token Hom op
      zero := @zero Hom op
      scale := @scale Hom op
      add := @add Hom op
      odd := @odd Hom op
      stack := @stack Hom op
      tensor := @tensor Hom op }
  VerticalLaws hom := by
  intro K A _ _ _
  intro Boundary GeneratingArrow LinearOperation GluingOperation Operation shape Inputs SortOf
  intro Tree inspect Raw make Operations identity cup cap cross dot token zero scale add odd
  intro stack tensor raw Equation Hom op diagram rules descent valid surj
  intro checks hom
  have P : RuleProjection raw hom diagram {e | ∃ family ∈ rules, e ∈ family} := by
    refine ⟨surj, fun b f g h => valid ⟨b, f, g⟩ h, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      refine (descent (.inl (.inl n)) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inl n))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 0))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 0)))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 1))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 1)))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 2))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 2)))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 3))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 3)))) (funext (fun i => Fin.elim0 i))
    · intro a
      refine (descent (.inl (.inr (.inr a))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inr a)))) (funext (fun i => Fin.elim0 i))
    · intro b
      refine (descent (.inr (.inl (.inl b))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inr (.inl (.inl b)))) (funext (fun i => Fin.elim0 i))
    · intro b k f
      let code : Operation := .inr (.inl (.inr (.inl (b, k))))
      refine (descent code (Fin.cases f (fun i => Fin.elim0 i))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (fun i => Fin.elim0 i)))
    · intro b f g
      let code : Operation := .inr (.inl (.inr (.inr (.inl b))))
      refine (descent code (Fin.cases f (Fin.cases g (fun i => Fin.elim0 i)))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
    · intro b f
      let code : Operation := .inr (.inl (.inr (.inr (.inr b))))
      refine (descent code (Fin.cases f (fun i => Fin.elim0 i))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (fun i => Fin.elim0 i)))
    · intro a b c f g
      let code : Operation := .inr (.inr (.inl (a, b, c)))
      refine (descent code (Fin.cases f (Fin.cases g (fun i => Fin.elim0 i)))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
    · intro a b c d f g
      let code : Operation := .inr (.inr (.inr ((a, b), (c, d))))
      refine (descent code (Fin.cases f (Fin.cases g (fun i => Fin.elim0 i)))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
  exact verticalLaws_of_families P checks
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


set_option maxHeartbeats 4000000 in
run_cmd IO.FS.writeFile "stage.txt" "private theorem verticalLaws ("

private theorem verticalLaws (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) :
    VerticalLaws (verticalOperations K A F) := by
  let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
  let apply := presentation.1
  let zeroAt (b : Nat × Nat) := apply (.inr (.inl (.inl b))) (fun j => Fin.elim0 j)
  let Hom : Nat × Nat → Type _ := fun b => type_of% (zeroAt b)
  exact verticalLaws_from_certificates K A
    (Hom := Hom) (diagram := fun {_} t => Quotient.mk _ t) apply
    presentation.2.down.1 presentation.2.down.2.1 presentation.2.down.2.2.2.1
    ⟨rfl, rfl, rfl, rfl, rfl⟩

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
  rw [laws.identity_tensor (op.stack (op.token label) (op.identity 1)),
    laws.identity_tensor (op.identity 1), laws.stack_identity, laws.stack_identity,
    laws.stack_identity, laws.tensor_unit, laws.stack_identity]
  rw [laws.tensor_identity, laws.stack_identity, laws.unit_stack] at interchange
  exact interchange

end ThroughStringWitness
namespace ThroughStringWitness
open AffineFrobeniusBrauerPresentation

private def diagramType {I : Type} {P : I → Prop} (_ : (i : I) → P i) : Type := I

private def bubbleType {B : Type} {P : List B → Prop} (_ : (bs : List B) → P bs) : Type := B

run_cmd IO.FS.writeFile "stage.txt" "private theorem decorated_vertical"

set_option maxHeartbeats 450000 in
private theorem decorated_vertical
    (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (purelyEven : F.1 1 = ⊥)
    (JPlus JMinus : Type)
    (positive : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
    (negative : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1)))
    (hPlus : ∀ i : JPlus, ∃ p : ZMod 2, (positive i : A) ∈ F.1 p)
    (hMinus : ∀ i : JMinus, ∃ p : ZMod 2, (negative i : A) ∈ F.1 p)
    (a : A) (iOne iA : JPlus) (oneLabel : (positive iOne : A) = 1)
    (bubbleLabel : (positive iA : A) = a) (evenZero : Even (0 : Nat)) :
    let op := verticalOperations K A F
    let R := _root_.RightTokenClosure K A F purelyEven
    let constructD := _root_.DecoratedBrauerMatchingSet K A F JPlus JMinus
      positive negative hPlus hMinus 1 1
    ∀ givenRepresentative : representativeFamilyType constructD,
      let D := constructD givenRepresentative
      op.tensor (a := 1) (b := 1) (c := 0) (d := 0) (op.token 1) (R.1 0 a) ∈ D.2.2.1 := by
  intro op R constructD givenRepresentative D
  let cert := D.2.2.2
  let m := throughMatching
  let marks : StringOf m → (JPlus ⊕ JMinus) × Nat := fun _ => (.inl iOne, 0)
  let bubble : bubbleType (cert.2.2.1 m marks) := ⟨(.inl iA, 0), evenZero⟩
  -- Step 2. The fixed complete family has an empty word at this matching.
  -- Use the actual D certificate to introduce the cut at its one live wire.
  have emptyWord := native_word_empty K A F JPlus JMinus positive negative hPlus hMinus D.1 m
  let d : diagramType cert.1 :=
    ⟨m, marks, [bubble],
      ⟨[0], ([], []), emptyWord, bottom_eq m, (top_eq m).symm⟩, by
        intro _ cupTile hc
        exact (List.not_mem_nil hc).elim⟩
  have member : D.2.1 d ∈ D.2.2.1 :=
    cert.2.2.1 d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2
  have singleton : (Multiset.toList (d.2.2.1 : Multiset _)) = [bubble] := by
    change (Multiset.toList ([bubble] : Multiset _)) = [bubble]
    rw [Multiset.coe_singleton, Multiset.toList_singleton]
  have rendered := cert.1 d
  simp only [singleton] at rendered
  let I := op.identity
  let S := op.stack (a := 1) (b := 1) (c := 1)
  let T := op.tensor (a := 1) (b := 1) (c := 0) (d := 0)
  let L := op.tensor (a := 0) (b := 0) (c := 1) (d := 1)
  let U := op.tensor (a := 0) (b := 0) (c := 0) (d := 0)
  let mark := fun i : JPlus => S (op.token (positive i : A)) (I 1)
  let closure := op.stack (a := 0) (b := 2) (c := 0)
      (op.stack (a := 0) (b := 2) (c := 2) op.cup
        (op.tensor (a := 1) (b := 1) (c := 1) (d := 1) (I 1) (mark iA))) op.cap
  change D.2.1 d = S (S (S (S (L (I 0) (mark iOne)) (I 1))
      (T (I 1) (U closure (I 0)))) (I 1)) (L (I 0) (I 1)) at rendered
  have rightClosure : closure = R.1 0 a := by
    change op.stack (a := 0) (b := 2) (c := 0)
      (op.stack (a := 0) (b := 2) (c := 2) op.cup
        (op.tensor (a := 1) (b := 1) (c := 1) (d := 1) (I 1)
          (S (op.token (positive iA : A)) (I 1)))) op.cap = R.1 0 a
    rw [bubbleLabel]
    exact (R.2.1 0 a).symm
  obtain ⟨_, _, _, _, _, _, _, evenIdentity, _, _, _, evenToken, _, evenBubble, exchange⟩ := R.2
  -- The horizontal cut first stacks the decorated strand below the
  -- bubble row. Even superinterchange makes their disjoint juxtaposition
  -- a tensor. Its four evenness premises come from the same closure certificate.
  have disjoint := exchange 1 1 1 0 0 0 (op.token (positive iOne : A)) (I 1) (I 0) (R.1 0 a)
    (evenToken _) (evenIdentity 1) (evenIdentity 0) (evenBubble 0 a)
  have placed := rendered.trans (congrArg
    (fun b => S (S (S (S (L (I 0) (mark iOne)) (I 1))
      (T (I 1) (U b (I 0)))) (I 1)) (L (I 0) (I 1))) rightClosure)
  have simplified := placed.trans
    (reduce_vertical_composite op (verticalLaws K A F) (positive iOne : A) (R.1 0 a) disjoint)
  have renderEq := simplified.trans (congrArg (fun x => T (op.token x) (R.1 0 a)) oneLabel)
  exact renderEq ▸ member

run_cmd IO.FS.writeFile "stage.txt" "private theorem evaluate_vertical"

private theorem evaluate_vertical
    (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (purelyEven : F.1 1 = ⊥)
    (a : A)
    (vanishes : (_root_.RightTokenClosure K A F purelyEven).1 0 a =
      (verticalOperations K A F).zero (0, 0)) :
    let R := _root_.RightTokenClosure K A F purelyEven
    let op := verticalOperations K A F
    let T := op.tensor (a := 1) (b := 1) (c := 0) (d := 0)
    T (op.token 1) (R.1 0 a) = T (op.identity 1) (R.1 0 a) ∧
    T (op.token 1) (R.1 0 a) = op.zero (1, 1) := by
  intro R op T
  -- Step 3. The unit-token and tensor-zero equations apply in the same
  -- indexed presentation as the decorated diagram and the bubble.
  have oneToken : op.token 1 = op.identity 1 := R.2.2.2.1
  constructor
  · exact congrArg (fun t => T t (R.1 0 a)) oneToken
  · rw [oneToken, vanishes]
    exact (verticalLaws K A F).tensor_zero (op.identity 1)

end ThroughStringWitness

run_cmd IO.FS.writeFile "stage.txt" "theorem DecoratedThroughStringWithZeroBubble"

theorem DecoratedThroughStringWithZeroBubble : (
let representativeFamilyType {I : Type} {Output : I → Type}
    (_constructor : (i : I) → Output i) : Type := I
let witnessStatement (K A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (degreeZero : F.1 0 = ⊤) (purelyEven : F.1 1 = ⊥)
    (positive : _root_.Module.Basis (_root_.Fin 5) K (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis (_root_.Fin 1) K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
    (a : A) : Prop :=
  let allEven (z : A) : z ∈ F.1 0 :=
    _root_.Eq.mpr (_root_.congrArg (fun S : _root_.Submodule K A => z ∈ S) degreeZero)
      _root_.Submodule.mem_top
  let constructD := _root_.DecoratedBrauerMatchingSet K A F (_root_.Fin 5) (_root_.Fin 1)
    positive negative
    (fun i => ⟨0, allEven (positive i : A)⟩)
    (fun i => ⟨0, allEven (negative i : A)⟩) 1 1
  let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
  let apply := presentation.1
  let zero (boundary : _root_.Nat × _root_.Nat) :=
    apply (.inr (.inl (.inl boundary))) (fun j => _root_.Fin.elim0 j)
  let Hom : _root_.Nat × _root_.Nat → Type _ := fun boundary => type_of% (zero boundary)
  let b : Hom (0, 0) := (_root_.RightTokenClosure K A F purelyEven).1 0 a
  let identity : Hom (1, 1) := apply (.inl (.inl 1)) (fun j => _root_.Fin.elim0 j)
  let tensor {r s t u : _root_.Nat} (left : Hom (r, s)) (right : Hom (t, u)) : Hom (r + t, s + u) :=
    apply (.inr (.inr (.inr ((r, s), (t, u)))))
      (_root_.Fin.cases left (_root_.Fin.cases right (fun j => _root_.Fin.elim0 j)))
  let token (label : A) : Hom (1, 1) :=
    apply (.inl (.inr (.inr label))) (fun j => _root_.Fin.elim0 j)
  let result (H : Type) (admissible : _root_.Set H) (f bare zero : H) : Prop :=
    f ∈ admissible ∧ f = bare ∧ f = zero
  let tensorOnUnit := @tensor 1 1 0 0
  (_root_.Exists fun iOne : _root_.Fin 5 => (positive iOne : A) = 1) ∧
  (_root_.Exists fun iA : _root_.Fin 5 => (positive iA : A) = a) ∧
  ∀ givenRepresentative : representativeFamilyType constructD,
    let D := constructD givenRepresentative
    result (Hom (1, 1)) D.2.2.1 (tensorOnUnit (token 1) b)
      (tensorOnUnit identity b) (zero (1, 1))
let G := _root_.Equiv.Perm (_root_.Fin 3)
let A := _root_.MonoidAlgebra _root_.Complex G
let data := _root_.ComplexS3GroupAlgebraData
let basis : _root_.Module.Basis G _root_.Complex A := data.2.1
let u : G := data.1.2.1
let v : G := data.1.2.2.1
let h : G := data.1.2.2.2
let a : A := data.2.2.1.1
let trace : _root_.LinearMap (_root_.RingHom.id _root_.Complex) A _root_.Complex :=
  data.2.2.2.1.1
let star : _root_.Module.End _root_.Complex A :=
  _root_.LinearEquiv.toLinearMap data.2.2.2.2.1.1
let grading : _root_.ZMod 2 → _root_.Submodule _root_.Complex A := data.2.2.2.2.2.1
∀ (F : _root_.SymmetricInvolutiveFrobeniusData _root_.Complex A)
  (hF : F.1 = grading ∧ F.2.1 = trace ∧ F.2.2.1 = star)
  (positive : _root_.Module.Basis (_root_.Fin 5) _root_.Complex
    (_root_.Module.End.eigenspace F.2.2.1 (1 : _root_.Complex)))
  (negative : _root_.Module.Basis (_root_.Fin 1) _root_.Complex
    (_root_.Module.End.eigenspace F.2.2.1 (-1 : _root_.Complex))),
  _root_.Set.range (fun i => (positive i : A)) = {basis 1, basis u, basis v, a, basis h + basis h⁻¹} →
  _root_.Set.range (fun i => (negative i : A)) = {basis h - basis h⁻¹} →
  let degreeZero : F.1 0 = ⊤ :=
    _root_.Eq.trans (_root_.congrFun hF.1 (0 : _root_.ZMod 2)) data.2.2.2.2.2.2.1
  let purelyEven : F.1 1 = ⊥ :=
    _root_.Eq.trans (_root_.congrFun hF.1 (1 : _root_.ZMod 2)) data.2.2.2.2.2.2.2
  witnessStatement _root_.Complex A F degreeZero purelyEven positive negative a
) :=
(by
  intro representativeFamilyType witnessStatement G A data basis u v h a trace star grading
    F hF positive negative positiveRange negativeRange degreeZero purelyEven
  have oneInRange : (1 : A) ∈ Set.range (fun i => (positive i : A)) := by
    rw [positiveRange]
    have basisOne : basis 1 = (1 : A) := rfl
    rw [← basisOne]
    exact Set.mem_insert _ _
  have aInRange : a ∈ Set.range (fun i => (positive i : A)) := by
    rw [positiveRange]
    exact Set.mem_insert_of_mem (basis 1) (Set.mem_insert_of_mem (basis u)
      (Set.mem_insert_of_mem (basis v) (Set.mem_insert a {basis h + basis h⁻¹})))
  obtain ⟨iOne, oneLabel⟩ := oneInRange
  obtain ⟨iA, bubbleLabel⟩ := aInRange
  -- The step 1 supplier indexes its bases by the explicit inversion
  -- map. Transport along hF while keeping their ambient vectors.
  let positiveEq := congrArg (fun T : Module.End Complex A => Module.End.eigenspace T 1) hF.2.2
  let negativeEq := congrArg (fun T : Module.End Complex A => Module.End.eigenspace T (-1)) hF.2.2
  let positive' := positive.map (LinearEquiv.ofEq _ _ positiveEq)
  let negative' := negative.map (LinearEquiv.ofEq _ _ negativeEq)
  have positiveRange' : Set.range (fun i => (positive' i : A)) =
      {basis 1, basis u, basis v, a, basis h + basis h⁻¹} := by
    simpa only [positive', Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply] using positiveRange
  have negativeRange' : Set.range (fun i => (negative' i : A)) =
      {basis h - basis h⁻¹} := by
    simpa only [negative', Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply] using negativeRange
  have bubble := _root_.AdmissibleUndottedBubbleVanishes F hF
    positive' negative' positiveRange' negativeRange'
  let allEven (z : A) : z ∈ F.1 0 :=
    Eq.mpr (congrArg (fun S : Submodule Complex A => z ∈ S) degreeZero) Submodule.mem_top
  let hPlus : ∀ i : Fin 5, ∃ p : ZMod 2, (positive i : A) ∈ F.1 p :=
    fun i => ⟨0, allEven (positive i : A)⟩
  let hMinus : ∀ i : Fin 1, ∃ p : ZMod 2, (negative i : A) ∈ F.1 p :=
    fun i => ⟨0, allEven (negative i : A)⟩
  refine ⟨⟨iOne, oneLabel⟩, ⟨iA, bubbleLabel⟩, ?_⟩
  intro givenRepresentative
  refine ⟨?_, ?_⟩
  · exact ThroughStringWitness.decorated_vertical Complex A F purelyEven (Fin 5) (Fin 1)
      positive negative hPlus hMinus a iOne iA oneLabel bubbleLabel bubble.1.2 givenRepresentative
  · exact ThroughStringWitness.evaluate_vertical Complex A F purelyEven a bubble.2)

#print axioms DecoratedThroughStringWithZeroBubble
