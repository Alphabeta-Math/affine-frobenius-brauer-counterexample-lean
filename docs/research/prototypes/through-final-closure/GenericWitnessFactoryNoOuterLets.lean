import WitnessPrefix
import Lean.Elab.Command

set_option maxHeartbeats 2000000
set_option Elab.async false
set_option stderrAsMessages false

namespace ThroughStringWitness

private theorem assemble_witness
    (K A : Type) [instField : Field K] [instRing : Ring A] [instAlg : Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (degreeZero : F.1 0 = ⊤) (purelyEven : F.1 1 = ⊥)
    (positive : Module.Basis (Fin 5) K (Module.End.eigenspace F.2.2.1 1))
    (negative : Module.Basis (Fin 1) K (Module.End.eigenspace F.2.2.1 (-1)))
    (a : A) (iOne iA : Fin 5) (oneLabel : (positive iOne : A) = 1)
    (bubbleLabel : (positive iA : A) = a) (evenZero : Even (0 : Nat)) :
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
  b = zero (0, 0) →
  (_root_.Exists fun iOne : _root_.Fin 5 => (positive iOne : A) = 1) ∧
  (_root_.Exists fun iA : _root_.Fin 5 => (positive iA : A) = a) ∧
  ∀ givenRepresentative : representativeFamilyType constructD,
    let D := constructD givenRepresentative
    result (Hom (1, 1)) D.2.2.1 (tensorOnUnit (token 1) b)
      (tensorOnUnit identity b) (zero (1, 1)) := by
  run_tac liftM (IO.eprintln "STAGE assembly intro")
  intro allEven constructD presentation apply zero Hom b identity tensor token result tensorOnUnit vanishes
  refine ⟨⟨iOne, oneLabel⟩, ⟨iA, bubbleLabel⟩, ?_⟩
  intro givenRepresentative D
  refine ⟨?_, ?_⟩
  · run_tac liftM (IO.eprintln "STAGE assembly member branch")
    let JPlus := Fin 5
    let JMinus := Fin 1
    have hPlus (i : JPlus) : ∃ p : ZMod 2, (positive i : A) ∈ F.1 p :=
      ⟨0, allEven (positive i : A)⟩
    have hMinus (i : JMinus) : ∃ p : ZMod 2, (negative i : A) ∈ F.1 p :=
      ⟨0, allEven (negative i : A)⟩
    run_tac do
      let arguments ← #[`K, `A, `instField, `instRing, `instAlg, `F, `purelyEven,
        `JPlus, `JMinus, `positive, `negative, `hPlus, `hMinus, `a, `iOne, `iA,
        `oneLabel, `bubbleLabel, `evenZero, `givenRepresentative].mapM
        (fun name => Lean.mkFVar <$> Lean.Elab.Tactic.getFVarId (Lean.mkIdent name))
      let proof := Lean.mkAppN (Lean.mkConst ``decorated_vertical) arguments
      Lean.Elab.Tactic.closeMainGoal `witnessMembership proof
  · run_tac liftM (IO.eprintln "STAGE assembly zero branch")
    run_tac do
      let arguments ← #[`K, `A, `instField, `instRing, `instAlg,
        `F, `purelyEven, `a, `vanishes].mapM
        (fun name => Lean.mkFVar <$> Lean.Elab.Tactic.getFVarId (Lean.mkIdent name))
      let proof := Lean.mkAppN (Lean.mkConst ``evaluate_vertical) arguments
      Lean.Elab.Tactic.closeMainGoal `witnessZero proof

end ThroughStringWitness

run_cmd liftM (IO.eprintln "STAGE assembly proof checked")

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
  -- Xiao, Theorem 4.1, steps 2–3. Samchuck–Schnarch, arXiv:2403.09103v2,
  -- Definition 4.3 (pp. 20–21), admits the positive label with zero dots.
  -- The label a = (12) − (23) is a commutator. The registered step 1 proof
  -- gives zero by cyclicity in the presentation, so the admitted morphism
  -- supplies the zero member that contradicts Conjecture 4.4 (p. 21).
  run_tac liftM (IO.eprintln "STAGE concrete intro")
  intro representativeFamilyType witnessStatement
  run_tac liftM (IO.eprintln "FACTORY_STAGE before generic named-statement factory")
  have witnessFactory :
      ∀ (K A : Type) [Field K] [Ring A] [Algebra K A]
        (F : _root_.SymmetricInvolutiveFrobeniusData K A)
        (degreeZero : F.1 0 = ⊤) (purelyEven : F.1 1 = ⊥)
        (positive : Module.Basis (Fin 5) K (Module.End.eigenspace F.2.2.1 1))
        (negative : Module.Basis (Fin 1) K (Module.End.eigenspace F.2.2.1 (-1)))
        (a : A) (iOne iA : Fin 5) (oneLabel : (positive iOne : A) = 1)
        (bubbleLabel : (positive iA : A) = a) (evenZero : Even (0 : Nat))
        (vanishes : (_root_.RightTokenClosure K A F purelyEven).1 0 a =
          (_root_.AffineFrobeniusBrauerPresentation K A F).1
            (.inr (.inl (.inl (0, 0)))) (fun j => Fin.elim0 j)),
          witnessStatement K A F degreeZero purelyEven positive negative a := by
    intro K A instField instRing instAlg F degreeZero purelyEven positive negative
      a iOne iA oneLabel bubbleLabel evenZero vanishes
    exact (without_expected_type
      (@ThroughStringWitness.assemble_witness K A instField instRing instAlg F
        degreeZero purelyEven positive negative a iOne iA oneLabel bubbleLabel evenZero vanishes))
  run_tac liftM (IO.eprintln "FACTORY_STAGE generic named-statement factory checked")
  intro G A data basis u v h a trace star grading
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
  run_tac liftM (IO.eprintln "STAGE basis transport checked")
  have bubble := _root_.AdmissibleUndottedBubbleVanishes F hF
    positive' negative' positiveRange' negativeRange'
  run_tac liftM (IO.eprintln "STAGE concrete bubble applied")
  have evenZero := bubble.1.2
  have vanishes := bubble.2
  run_tac do
    let arguments ← #[`F, `degreeZero, `purelyEven, `positive, `negative,
      `a, `iOne, `iA, `oneLabel, `bubbleLabel, `evenZero, `vanishes].mapM
      (fun name => Lean.mkFVar <$> Lean.Elab.Tactic.getFVarId (Lean.mkIdent name))
    let factory ← Lean.Elab.Tactic.getFVarId (Lean.mkIdent `witnessFactory)
    Lean.Elab.Tactic.withMainContext do
      let dataType := (← Lean.Meta.inferType arguments[0]!).consumeMData
      unless dataType.isAppOfArity ``SymmetricInvolutiveFrobeniusData 5 do
        throwError "expected Frobenius data with its exact five given arguments"
      let proof := Lean.mkAppN (Lean.mkFVar factory) (dataType.getAppArgs ++ arguments)
      let goal ← Lean.Elab.Tactic.getMainGoal
      let actual ← Lean.Meta.inferType proof
      let expected ← goal.getType
      let actualZetaOnly ← Lean.Meta.zetaReduce actual (zetaDelta := false)
      let expectedZetaOnly ← Lean.Meta.zetaReduce expected (zetaDelta := false)
      liftM (IO.eprintln s!"FACTORY_SHAPE actual(let={actual.isLet},app={actual.isApp},fvar={actual.isFVar},mvar={actual.isMVar},args={actual.getAppNumArgs}) expected(let={expected.isLet},app={expected.isApp},fvar={expected.isFVar},mvar={expected.isMVar},args={expected.getAppNumArgs}) zetaOnly(actualLet={actualZetaOnly.isLet},actualArgs={actualZetaOnly.getAppNumArgs},expectedLet={expectedZetaOnly.isLet},expectedArgs={expectedZetaOnly.getAppNumArgs},sameHead={actualZetaOnly.getAppFn == expectedZetaOnly.getAppFn})")
      liftM (IO.eprintln s!"FACTORY_STAGE concrete application ({actual.approxDepth}, {expected.approxDepth}) expected_fvar={expected.isFVar} expected_mvar={expected.isMVar} same_head={actual.getAppFn == expected.getAppFn}")
      Lean.Elab.Tactic.closeMainGoal `concreteNamedWitness proof
  run_tac liftM (IO.eprintln "FACTORY_STAGE concrete goal assigned"))

#print axioms DecoratedThroughStringWithZeroBubble
