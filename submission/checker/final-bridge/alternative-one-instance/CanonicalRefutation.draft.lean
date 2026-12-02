-- Reused from ZeroInDecoratedSet.lean at ff8d2a8894fd84dfb20c5e7eb387901a3252042f (Apache-2.0).
set_option maxHeartbeats 2000000 in
/-- The reviewed independence and basis predicates agree with the presented zero.
A member equal to that zero therefore rules out both predicates. -/
private theorem zeroInDecoratedSet :
let LinearOperations (K : Type) := Σ V : Type, V × (V → V → V) × (K → V → V)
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
∀ (K : Type) [Field K] (H : LinearOperations K) (D : Set H.1),
  H.2.1 ∈ D → ¬ independent K H D ∧ ¬ isBasis K H D
 := by
  intro LinearOperations hasLinearStructure independent isBasis K field H D zeroMember
  have excludesZero (additive : AddCommMonoid H.1) (module : @Module K H.1 _ additive)
      (zeroAgreement : letI := additive; (0 : H.1) = H.2.1)
      (indep : letI := additive; letI := module; LinearIndepOn K (id : H.1 → H.1) D) :
      False := by
    letI := additive
    letI := module
    have member : (0 : H.1) ∈ D := by
      rw [zeroAgreement]
      exact zeroMember
    exact indep.ne_zero member rfl
  constructor
  · rintro ⟨additive, module, ⟨zeroAgreement, _⟩, _, indep⟩
    exact excludesZero additive module zeroAgreement indep
  · rintro ⟨additive, module, ⟨zeroAgreement, _⟩, _, indep, _⟩
    exact excludesZero additive module zeroAgreement indep


-- Name the let-bound predicates of the reviewed endpoint so the witness
-- and the contradiction are checked separately in smaller contexts.
set_option maxHeartbeats 2000000 in
private abbrev refutationFamilyType {I : Type} {Output : I → Type}
    (_constructor : (i : I) → Output i) : Type := I

set_option maxHeartbeats 2000000 in
private abbrev RefutationOperations (K : Type) := Σ V : Type, V × (V → V → V) × (K → V → V)

set_option maxHeartbeats 2000000 in
private noncomputable def refutationHomOperations (K A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (b : _root_.Nat × _root_.Nat) :
    RefutationOperations K :=
  let apply := (_root_.AffineFrobeniusBrauerPresentation K A F).1
  let zero := apply (.inr (.inl (.inl b))) (fun j => _root_.Fin.elim0 j)
  let H := type_of% zero
  let add (x y : H) : H := apply (.inr (.inl (.inr (.inr (.inl b)))))
    (_root_.Fin.cases x (_root_.Fin.cases y (fun j => _root_.Fin.elim0 j)))
  let scale (c : K) (x : H) : H :=
    apply (.inr (.inl (.inr (.inl (b, c))))) (_root_.Fin.cases x (fun j => _root_.Fin.elim0 j))
  ⟨H, zero, add, scale⟩

set_option maxHeartbeats 2000000 in
private noncomputable def refutationHasLinearStructure (K : Type) [_root_.Field K] (H : RefutationOperations K)
    (property : (additive : _root_.AddCommMonoid H.1) → @_root_.Module K H.1 _ additive → Prop) :
    Prop :=
  ∃ (additive : _root_.AddCommMonoid H.1) (module : @_root_.Module K H.1 _ additive),
    (letI := additive; (0 : H.1) = H.2.1 ∧ (fun x y : H.1 => x + y) = H.2.2.1) ∧
    (letI := additive; letI := module; (fun (c : K) (x : H.1) => c • x) = H.2.2.2) ∧
    property additive module

set_option maxHeartbeats 2000000 in
private noncomputable def refutationIndependent (K : Type) [_root_.Field K] (H : RefutationOperations K) (D : _root_.Set H.1) : Prop :=
  refutationHasLinearStructure K H (fun additive module =>
    letI := additive
    letI := module
    _root_.LinearIndepOn K (_root_.id : H.1 → H.1) D)

set_option maxHeartbeats 2000000 in
private noncomputable def refutationIsBasis (K : Type) [_root_.Field K] (H : RefutationOperations K) (D : _root_.Set H.1) : Prop :=
  refutationHasLinearStructure K H (fun additive module =>
    letI := additive
    letI := module
    _root_.LinearIndepOn K (_root_.id : H.1 → H.1) D ∧ _root_.Submodule.span K D = ⊤)

set_option maxHeartbeats 2000000 in
private abbrev refutationFamily (K A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type)
    (positive : _root_.Module.Basis JPlus K (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis JMinus K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (positive i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (negative i : A) ∈ F.1 p)
    (r s : Nat) : Type :=
  refutationFamilyType (_root_.DecoratedBrauerMatchingSet K A F JPlus JMinus
    positive negative plusHomogeneous minusHomogeneous r s)

set_option maxHeartbeats 2000000 in
private noncomputable def refutationDecoratedSet (K A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type)
    (positive : _root_.Module.Basis JPlus K (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis JMinus K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (positive i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (negative i : A) ∈ F.1 p)
    (r s : Nat) :
    refutationFamily K A F JPlus JMinus positive negative plusHomogeneous minusHomogeneous r s →
      Set (refutationHomOperations K A F (r, s)).1 :=
  fun givenRepresentative =>
    (_root_.DecoratedBrauerMatchingSet K A F JPlus JMinus positive negative
      plusHomogeneous minusHomogeneous r s givenRepresentative).2.2.1

set_option maxHeartbeats 2000000 in
private noncomputable def refutationBasisForAll : Prop :=
  ∀ (K A : Type 0) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type 0)
    (positive : _root_.Module.Basis JPlus K (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis JMinus K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (positive i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (negative i : A) ∈ F.1 p)
    (r s : _root_.Nat),
    ∀ givenRepresentative : refutationFamilyType
      (refutationDecoratedSet K A F JPlus JMinus positive negative plusHomogeneous minusHomogeneous r s),
    refutationIsBasis K (refutationHomOperations K A F (r, s))
      (refutationDecoratedSet K A F JPlus JMinus positive negative plusHomogeneous minusHomogeneous r s
        givenRepresentative)

set_option maxHeartbeats 2000000 in
private abbrev refutationSetProp {M : Type} (D : Set M) (f : M) : Prop :=
  f ∈ D

set_option maxHeartbeats 2000000 in
private def refutationConcrete : Prop :=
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
  let H := refutationHomOperations _root_.Complex A F (1, 1)
  let choicesD := refutationDecoratedSet _root_.Complex A F (_root_.Fin 5) (_root_.Fin 1) positive negative
    (fun i => ⟨0, allEven (positive i : A)⟩)
    (fun i => ⟨0, allEven (negative i : A)⟩) 1 1
  ∃ givenRepresentative : refutationFamilyType choicesD,
    let D := choicesD givenRepresentative
    refutationSetProp D H.2.1 ∧ ¬ refutationIndependent _root_.Complex H D ∧ ¬ refutationIsBasis _root_.Complex H D))

set_option maxHeartbeats 2000000 in
private theorem refutationConcreteProof : refutationConcrete := by
  delta refutationConcrete
  intro G A data basis u v h a trace star grading
  have permitted := _root_.AllAlgebraAndBasisHypotheses.1
  let F := Classical.choose permitted
  have hF := Classical.choose_spec permitted
  have bases := _root_.AllAlgebraAndBasisHypotheses.2.1
  let originalPositive := Classical.choose bases
  have negativeAndRanges := Classical.choose_spec bases
  let originalNegative := Classical.choose negativeAndRanges
  have ranges := Classical.choose_spec negativeAndRanges
  have originalPositiveRange := ranges.1
  have originalNegativeRange := ranges.2.1
  -- Name the existential witnesses directly. Eliminating the existentials
  -- into the full dependent target repeatedly elaborates the presentation.
  -- Proposition 3.1 supplies the two full bases under the concrete star.
  -- Transport them to F's eigenspaces using the equality of the star maps.
  have plusEq : Module.End.eigenspace star 1 = Module.End.eigenspace F.2.2.1 1 :=
    congrArg (fun t : Module.End Complex A => Module.End.eigenspace t 1) hF.2.2.symm
  have minusEq : Module.End.eigenspace star (-1) = Module.End.eigenspace F.2.2.1 (-1) :=
    congrArg (fun t : Module.End Complex A => Module.End.eigenspace t (-1)) hF.2.2.symm
  let positive := originalPositive.map (LinearEquiv.ofEq _ _ plusEq)
  let negative := originalNegative.map (LinearEquiv.ofEq _ _ minusEq)
  have positiveValues (i : Fin 5) : (positive i : A) = (originalPositive i : A) := by
    exact (LinearEquiv.coe_ofEq_apply plusEq (originalPositive i))
  have negativeValues (i : Fin 1) : (negative i : A) = (originalNegative i : A) := by
    exact (LinearEquiv.coe_ofEq_apply minusEq (originalNegative i))
  have positiveRange : Set.range (fun i => (positive i : A)) =
      {basis 1, basis u, basis v, a, basis h + basis h⁻¹} :=
    (congrArg Set.range (funext positiveValues)).trans originalPositiveRange
  have negativeRange : Set.range (fun i => (negative i : A)) = {basis h - basis h⁻¹} :=
    (congrArg Set.range (funext negativeValues)).trans originalNegativeRange
  have degreeZero : F.1 0 = ⊤ :=
    (congrFun hF.1 (0 : ZMod 2)).trans data.2.2.2.2.2.2.1
  have allEven (x : A) : x ∈ F.1 0 :=
    Eq.mpr (congrArg (fun S : Submodule Complex A => x ∈ S) degreeZero) Submodule.mem_top
  have hPlus (i : Fin 5) : ∃ p : ZMod 2, (positive i : A) ∈ F.1 p :=
    ⟨0, allEven (positive i : A)⟩
  have hMinus (i : Fin 1) : ∃ p : ZMod 2, (negative i : A) ∈ F.1 p :=
    ⟨0, allEven (negative i : A)⟩
  let choicesD := refutationDecoratedSet Complex A F (Fin 5) (Fin 1) positive negative hPlus hMinus 1 1
  let givenRepresentative : refutationFamilyType choicesD :=
    ThroughStringWitness.completeThroughStringFamily Complex A F (Fin 5) (Fin 1)
      positive negative hPlus hMinus
  -- Equation (7) supplies a concrete commutator, and cyclicity proves
  -- its zero-dot bubble zero inside the presented source category.
  have purelyEven : F.1 1 = ⊥ :=
    (congrFun hF.1 (1 : ZMod 2)).trans data.2.2.2.2.2.2.2
  have oneInRange : (1 : A) ∈ Set.range (fun i => (positive i : A)) := by
    rw [positiveRange]
    have basisOne : basis 1 = (1 : A) := rfl
    rw [← basisOne]
    exact Set.mem_insert _ _
  have aInRange : a ∈ Set.range (fun i => (positive i : A)) := by
    rw [positiveRange]
    exact Set.mem_insert_of_mem (basis 1) (Set.mem_insert_of_mem (basis u)
      (Set.mem_insert_of_mem (basis v) (Set.mem_insert a {basis h + basis h⁻¹})))
  let iOne := Classical.choose oneInRange
  have oneLabel := Classical.choose_spec oneInRange
  let iA := Classical.choose aInRange
  have bubbleLabel := Classical.choose_spec aInRange
  let x : A := basis data.1.1 * basis h⁻¹
  let y : A := basis h
  have commutator : a = x * y - y * x :=
    _root_.AllAlgebraAndBasisHypotheses.2.2.2.2.2.2
  have inSpan : a ∈ Submodule.span Complex {c : A | ∃ x y : A, c = x * y - y * x} :=
    Submodule.subset_span (show a ∈ {c : A | ∃ x y : A, c = x * y - y * x}
      from ⟨x, y, commutator⟩)
  have nativeZeroMember := ThroughStringWitness.canonicalZeroMember Complex A F purelyEven
    (Fin 5) (Fin 1) positive negative hPlus hMinus a iOne iA oneLabel bubbleLabel inSpan
  refine ⟨F, hF, positive, negative, positiveRange, negativeRange, ?_⟩
  intro H' choicesD'
  refine ⟨givenRepresentative, ?_⟩
  intro D'
  -- Use the exact Hom operations and set let-bound by the witness clause.
  -- The zero-membership helper is the same Set membership predicate.
  -- Supply the exact target to the proof term to avoid elaborator reduction
  -- of the concrete quotient. The kernel checks definitional equality.
  have exactZero : @refutationSetProp H'.1 D' H'.2.1 := by
    exact (without_expected_type (nativeZeroMember))
  -- Step 4 uses LinearIndepOn.ne_zero for the singleton coefficient obstruction.
  have exactFailures := zeroInDecoratedSet Complex H' D' exactZero
  exact (without_expected_type And.intro exactZero exactFailures)

set_option maxHeartbeats 2000000 in
private theorem refutationDisproof : ¬ refutationBasisForAll := by
  intro universal
  obtain ⟨F, hF, positive, negative, _, _, givenRepresentative, _, _, notBasis⟩ :=
    refutationConcreteProof
  let G := Equiv.Perm (Fin 3)
  let A := MonoidAlgebra Complex G
  let data := ComplexS3GroupAlgebraData
  have degreeZero : F.1 0 = ⊤ :=
    (congrFun hF.1 (0 : ZMod 2)).trans data.2.2.2.2.2.2.1
  have allEven (x : A) : x ∈ F.1 0 :=
    Eq.mpr (congrArg (fun S : Submodule Complex A => x ∈ S) degreeZero) Submodule.mem_top
  have hPlus (i : Fin 5) : ∃ p : ZMod 2, (positive i : A) ∈ F.1 p :=
    ⟨0, allEven (positive i : A)⟩
  have hMinus (i : Fin 1) : ∃ p : ZMod 2, (negative i : A) ∈ F.1 p :=
    ⟨0, allEven (negative i : A)⟩
  -- Instantiate every argument of the universal claim with the same data.
  have fromUniversal := universal Complex A F (Fin 5) (Fin 1)
    positive negative hPlus hMinus 1 1 givenRepresentative
  exact notBasis fromUniversal

set_option maxHeartbeats 2000000 in
theorem RefutationOfThePrintedUniversalConjecture : (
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
) :=
(by
  -- Hand the conjunction of the two checked lemmas to the kernel with
  -- the reviewed target, avoiding normalization of either presentation.
  exact (without_expected_type (@And.intro refutationConcrete (¬ refutationBasisForAll) refutationConcreteProof refutationDisproof)))
