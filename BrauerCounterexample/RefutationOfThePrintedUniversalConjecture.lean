import BrauerCounterexample.AllAlgebraAndBasisHypotheses
import BrauerCounterexample.DecoratedThroughStringWithZeroBubble
import BrauerCounterexample.DecoratedBrauerMatchingSet
import BrauerCounterexample.ComplexS3GroupAlgebraData
import BrauerCounterexample.AffineFrobeniusBrauerPresentation

set_option maxHeartbeats 2000000

set_option Elab.async false
set_option linter.unusedVariables false

-- Reused from ZeroInDecoratedSet.lean at ff8d2a8894fd84dfb20c5e7eb387901a3252042f (Apache-2.0).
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

attribute [local irreducible] AffineFrobeniusBrauerPresentation DecoratedBrauerMatchingSet
  ComplexS3GroupAlgebraData

-- Name the let-bound predicates of the reviewed endpoint to keep the
-- witness and contradiction in smaller elaboration contexts. The endpoint
-- still states the concrete counterexample and the Type 0 instance of
-- the universal claim, refuted by specialization to that witness.
private abbrev refutationFamilyType {I : Type} {Output : I → Type}
    (_constructor : (i : I) → Output i) : Type := I

private abbrev RefutationOperations (K : Type) := Σ V : Type, V × (V → V → V) × (K → V → V)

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

private noncomputable def refutationHasLinearStructure (K : Type) [_root_.Field K] (H : RefutationOperations K)
    (property : (additive : _root_.AddCommMonoid H.1) → @_root_.Module K H.1 _ additive → Prop) :
    Prop :=
  ∃ (additive : _root_.AddCommMonoid H.1) (module : @_root_.Module K H.1 _ additive),
    (letI := additive; (0 : H.1) = H.2.1 ∧ (fun x y : H.1 => x + y) = H.2.2.1) ∧
    (letI := additive; letI := module; (fun (c : K) (x : H.1) => c • x) = H.2.2.2) ∧
    property additive module

private noncomputable def refutationIndependent (K : Type) [_root_.Field K] (H : RefutationOperations K) (D : _root_.Set H.1) : Prop :=
  refutationHasLinearStructure K H (fun additive module =>
    letI := additive
    letI := module
    _root_.LinearIndepOn K (_root_.id : H.1 → H.1) D)

private noncomputable def refutationIsBasis (K : Type) [_root_.Field K] (H : RefutationOperations K) (D : _root_.Set H.1) : Prop :=
  refutationHasLinearStructure K H (fun additive module =>
    letI := additive
    letI := module
    _root_.LinearIndepOn K (_root_.id : H.1 → H.1) D ∧ _root_.Submodule.span K D = ⊤)

private abbrev refutationFamily (K A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type)
    (positive : _root_.Module.Basis JPlus K (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis JMinus K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (positive i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (negative i : A) ∈ F.1 p)
    (r s : Nat) : Type :=
  refutationFamilyType (_root_.DecoratedBrauerMatchingSet K A F JPlus JMinus
    positive negative plusHomogeneous minusHomogeneous r s)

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

private abbrev refutationSetProp {M : Type} (D : Set M) (f : M) : Prop :=
  f ∈ D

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
  -- Xiao, Theorem 4.1, steps 1–3. The repaired Through module
  -- (source SHA-256 99ca22fcfca2443b793b4317344acc2b69b7516752c033c2701e509f09524259)
  -- supplies the complete empty-word family and proves membership,
  -- removal of the identity token, and internal vanishing in the same
  -- presented category. hF gives the purely even grading, and the two
  -- transported ranges supply the labels for the registered theorem.
  -- In Samchuck–Schnarch, arXiv:2403.09103v2, Definition 4.3, pp. 20–21,
  -- the positive label a = (12) − (23) allows zero dots. As a commutator,
  -- its bubble vanishes by internal token-closure cyclicity. Tensoring
  -- it on the right of the identity strand gives a zero member of D(1,1),
  -- which refutes the universal basis claim of Conjecture 4.4, p. 21.
  have through := _root_.DecoratedThroughStringWithZeroBubble
    F hF positive negative positiveRange negativeRange
  have rendered := through.2.2 givenRepresentative
  -- Transport membership with a symbolic carrier and set, so the motive
  -- is elaborated without opening the presentation or its renderer.
  have zeroMemberOfWitness {M : Type} {S : Set M} {f bare z : M}
      (witness : f ∈ S ∧ f = bare ∧ f = z) : z ∈ S :=
    witness.2.2 ▸ witness.1
  have nativeZeroMember := without_expected_type zeroMemberOfWitness rendered
  refine ⟨F, hF, positive, negative, positiveRange, negativeRange, ?_⟩
  intro H' choicesD'
  refine ⟨givenRepresentative, ?_⟩
  intro D'
  -- Use the exact Hom operations and set let-bound by the witness clause.
  -- The zero-membership helper is the same Set membership predicate.
  -- Supply the exact target to the proof term to avoid elaborator reduction
  -- of the concrete quotient. The kernel checks definitional equality.
  have exactZero : @refutationSetProp H'.1 D' H'.2.1 := by
    run_tac do
      let value ← Lean.Elab.Tactic.getFVarId (Lean.mkIdent `nativeZeroMember)
      let target ← (← Lean.Elab.Tactic.getMainGoal).getType
      Lean.Elab.Tactic.closeMainGoal `nativeMembership
        (Lean.Meta.mkExpectedPropHint (Lean.mkFVar value) target)
  -- Step 4. The audited zeroInDecoratedSet uses LinearIndepOn.ne_zero,
  -- which proves the singleton coefficient obstruction in mathlib.
  -- Deduplicating equal morphisms in D still leaves the zero member.
  have exactFailures := zeroInDecoratedSet Complex H' D' exactZero
  exact (without_expected_type And.intro exactZero exactFailures)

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
  run_tac do
    let concrete := Lean.mkConst ``refutationConcrete
    let counterexample := Lean.mkApp (Lean.mkConst ``Not)
      (Lean.mkConst ``refutationBasisForAll)
    let proof := Lean.mkAppN (Lean.mkConst ``And.intro)
      #[concrete, counterexample, Lean.mkConst ``refutationConcreteProof,
        Lean.mkConst ``refutationDisproof]
    let target ← (← Lean.Elab.Tactic.getMainGoal).getType
    Lean.Elab.Tactic.closeMainGoal `reviewedRefutation
      (Lean.Meta.mkExpectedPropHint proof target))
