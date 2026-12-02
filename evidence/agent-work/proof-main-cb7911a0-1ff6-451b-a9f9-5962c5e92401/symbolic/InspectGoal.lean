import WitnessPrefix

set_option maxHeartbeats 2000000
set_option Elab.async false
set_option stderrAsMessages false

namespace ThroughStringWitness

-- Assemble the vertical singleton decoration and both evaluation equations
-- with the field, algebra and presentation still symbolic. This keeps the
-- indexed Hom and decorated set from expanding at the concrete C[S3].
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
  intro allEven constructD presentation apply zero Hom b identity tensor token result tensorOnUnit vanishes
  refine ⟨⟨iOne, oneLabel⟩, ⟨iA, bubbleLabel⟩, ?_⟩
  intro givenRepresentative D
  refine ⟨?_, ?_⟩
  · -- Step 2. The exact D range witness is valid for the supplied family.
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
  · -- Step 3. Use the unit-token and tensor-zero equations in the same Hom.
    run_tac do
      let arguments ← #[`K, `A, `instField, `instRing, `instAlg,
        `F, `purelyEven, `a, `vanishes].mapM
        (fun name => Lean.mkFVar <$> Lean.Elab.Tactic.getFVarId (Lean.mkIdent name))
      let proof := Lean.mkAppN (Lean.mkConst ``evaluate_vertical) arguments
      Lean.Elab.Tactic.closeMainGoal `witnessZero proof

end ThroughStringWitness

theorem DecoratedThroughStringWithZeroBubble : (let representativeFamilyType {I : Type} {Output : I → Type}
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
  witnessStatement _root_.Complex A F degreeZero purelyEven positive negative a) :=
(by
  -- Xiao, Theorem 4.1, steps 2–3. In Definition 4.3 of Samchuck–Schnarch,
  -- arXiv:2403.09103v2, pp. 20–21, the positive label a = (12) − (23)
  -- gives an admissible bubble with zero dots. Step 1 proves its vanishing
  -- by commutator cyclicity in the presented category. The resulting
  -- zero member of the proposed set is the defect in Conjecture 4.4, p. 21.
  -- Assemble the conclusions at the shared local predicate before
  -- specializing to C[S3]. At (1,1), the matching must be the vertical
  -- strand, and the representative certificate forces an empty word.
  -- The empty-word cut supports the bottom token and the single right
  -- bubble. This justifies the manuscript's choice for every given family.
  run_tac liftM (IO.eprintln "PROBE accepted type elaborated")
  intro representativeFamilyType witnessStatement
  have witnessFactory :
      ∀ (K A : Type) [Field K] [Ring A] [Algebra K A]
        (F : _root_.SymmetricInvolutiveFrobeniusData K A)
        (degreeZero : F.1 0 = ⊤) (purelyEven : F.1 1 = ⊥)
        (positive : Module.Basis (Fin 5) K (Module.End.eigenspace F.2.2.1 1))
        (negative : Module.Basis (Fin 1) K (Module.End.eigenspace F.2.2.1 (-1)))
        (a : A) (iOne iA : Fin 5) (oneLabel : (positive iOne : A) = 1)
        (bubbleLabel : (positive iA : A) = a) (evenZero : Even (0 : Nat)),
        a ∈ Submodule.span K {c : A | ∃ x y : A, c = x * y - y * x} →
          witnessStatement K A F degreeZero purelyEven positive negative a := by
    intro K A instField instRing instAlg F degreeZero purelyEven positive negative
      a iOne iA oneLabel bubbleLabel evenZero inSpan
    -- Use the same registered span-vanishing clause as
    -- AdmissibleUndottedBubbleVanishes, with the presentation still symbolic.
    have vanishes := (_root_.CyclicTokenClosure K A F purelyEven 0).2.2 a inSpan
    exact (without_expected_type
      (@ThroughStringWitness.assemble_witness K A instField instRing instAlg F
        degreeZero purelyEven positive negative a iOne iA oneLabel bubbleLabel evenZero vanishes))
  run_tac liftM (IO.eprintln "PROBE local symbolic factory elaborated")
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
  -- Name the two witnesses without eliminating the existentials into
  -- the large concrete goal. This preserves the local predicate application.
  let iOne := Classical.choose oneInRange
  have oneLabel := Classical.choose_spec oneInRange
  let iA := Classical.choose aInRange
  have bubbleLabel := Classical.choose_spec aInRange
  -- Proposition 3.1, equation (7), gives these concrete commutator factors.
  -- Pass their span membership to the factory. This keeps the conversion
  -- between the two presentations of the closure-zero equality symbolic.
  let x : A := basis data.1.1 * basis h⁻¹
  let y : A := basis h
  have commutator : a = x * y - y * x :=
    _root_.AllAlgebraAndBasisHypotheses.2.2.2.2.2.2
  have inSpan : a ∈ Submodule.span Complex {c : A | ∃ x y : A, c = x * y - y * x} :=
    Submodule.subset_span (show a ∈ {c : A | ∃ x y : A, c = x * y - y * x}
      from ⟨x, y, commutator⟩)
  have evenZero : Even (0 : Nat) := ⟨0, rfl⟩
  -- Apply the factory with the exact class arguments carried by F.
  -- The supplied basis vectors still determine the decorations in D.
  run_tac do
    let arguments ← #[`F, `degreeZero, `purelyEven, `positive, `negative,
      `a, `iOne, `iA, `oneLabel, `bubbleLabel, `evenZero, `inSpan].mapM
      (fun name => Lean.mkFVar <$> Lean.Elab.Tactic.getFVarId (Lean.mkIdent name))
    let factory ← Lean.Elab.Tactic.getFVarId (Lean.mkIdent `witnessFactory)
    Lean.Elab.Tactic.withMainContext do
      let dataType := (← Lean.Meta.inferType arguments[0]!).consumeMData
      unless dataType.isAppOfArity ``SymmetricInvolutiveFrobeniusData 5 do
        throwError "expected Frobenius data with its exact five given arguments"
      let proof := Lean.mkAppN (Lean.mkFVar factory) (dataType.getAppArgs ++ arguments)
      let goal ← Lean.Elab.Tactic.getMainGoal
      let target ← goal.getType
      let actual ← Lean.Meta.inferType proof
      let actualHead := actual.consumeMData.headBeta.consumeMData
      let targetHead := target.consumeMData.headBeta.consumeMData
      liftM (IO.eprintln s!"PROBE same predicate head {actualHead.getAppFn == targetHead.getAppFn}; argument counts {actualHead.getAppNumArgs}, {targetHead.getAppNumArgs}")
      let actualArgs := actualHead.getAppArgs
      let targetArgs := targetHead.getAppArgs
      if actualArgs.size == targetArgs.size then
        for i in [:actualArgs.size] do
          liftM (IO.eprintln s!"PROBE predicate argument {i}: structurally equal {actualArgs[i]! == targetArgs[i]!}")
      let mut partialApplication := Lean.mkFVar factory
      let exactArguments := dataType.getAppArgs ++ arguments
      for i in [:exactArguments.size] do
        let argument := exactArguments[i]!
        let factoryType ← Lean.Meta.whnf (← Lean.Meta.inferType partialApplication)
        let argumentType ← Lean.Meta.inferType argument
        unless factoryType.isForall do
          throwError "factory argument {i} does not have a binder"
        let expectedType := factoryType.bindingDomain!
        liftM (IO.eprintln s!"PROBE factory argument {i} structurally equal {expectedType.consumeMData == argumentType.consumeMData}")
        unless ← Lean.Meta.isDefEq expectedType argumentType do
          throwError "factory argument {i} does not have the expected type"
        partialApplication := Lean.mkApp partialApplication argument
      liftM (IO.eprintln "PROBE factory arguments checked")
      unless ← Lean.Meta.isDefEq actual target do
        throwError "factory result and the reviewed target are not definitionally equal"
      liftM (IO.eprintln "PROBE target conversion checked")
      Lean.Elab.Tactic.closeMainGoal `concreteNamedWitness
        (Lean.Meta.mkExpectedPropHint proof target))

#print axioms DecoratedThroughStringWithZeroBubble
