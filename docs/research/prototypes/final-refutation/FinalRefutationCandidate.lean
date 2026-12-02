import BrauerCounterexample.DecoratedThroughStringWithZeroBubble
import ZeroInDecoratedSet

/- UNCOMPILED optional support candidate. No native proof credit.
   The endpoint type below is copied byte-for-byte from state.json.
   FullThrough is an actual imported supplier; no geometric assumptions added. -/
namespace FinalRefutationSupport

private noncomputable def transportEigenbasis
    {K A I : Type} [Field K] [Ring A] [Algebra K A]
    {f g : Module.End K A} (h : f = g) (c : K)
    (b : Module.Basis I K (Module.End.eigenspace g c)) :
    Module.Basis I K (Module.End.eigenspace f c) := by
  subst g
  exact b

private theorem transportEigenbasis_val
    {K A I : Type} [Field K] [Ring A] [Algebra K A]
    {f g : Module.End K A} (h : f = g) (c : K)
    (b : Module.Basis I K (Module.End.eigenspace g c)) (i : I) :
    (transportEigenbasis h c b i : A) = (b i : A) := by
  subst g
  rfl

private theorem zeroMember_of_witness {H : Type} {D : Set H} {f bare z : H}
    (h : f ∈ D ∧ f = bare ∧ f = z) : z ∈ D := by
  exact h.2.2 ▸ h.1

end FinalRefutationSupport

theorem RefutationCandidate : (let representativeFamilyType {I : Type} {Output : I → Type}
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
¬ smallUniverseInstance ) := by
  intro representativeFamilyType LinearOperations homOperations hasLinearStructure
    independent isBasis decoratedSet smallUniverseInstance
    G A data basis u v h a trace star grading
  have counterexample :
      ∃ (F : SymmetricInvolutiveFrobeniusData Complex A)
        (hF : F.1 = grading ∧ F.2.1 = trace ∧ F.2.2.1 = star)
        (positive : Module.Basis (Fin 5) Complex (Module.End.eigenspace F.2.2.1 1))
        (negative : Module.Basis (Fin 1) Complex (Module.End.eigenspace F.2.2.1 (-1))),
      Set.range (fun i => (positive i : A)) = {basis 1, basis u, basis v, a, basis h + basis h⁻¹} ∧
      Set.range (fun i => (negative i : A)) = {basis h - basis h⁻¹} ∧
      (let degreeZero : F.1 0 = ⊤ :=
        Eq.trans (congrFun hF.1 (0 : ZMod 2)) data.2.2.2.2.2.2.1
       let allEven (x : A) : x ∈ F.1 0 :=
         Eq.mpr (congrArg (fun S : Submodule Complex A => x ∈ S) degreeZero) Submodule.mem_top
       let H := homOperations Complex A F (1,1)
       let choicesD := decoratedSet Complex A F (Fin 5) (Fin 1) positive negative
         (fun i => ⟨0, allEven (positive i : A)⟩)
         (fun i => ⟨0, allEven (negative i : A)⟩) 1 1
       ∃ givenRepresentative : representativeFamilyType choicesD,
         let D := choicesD givenRepresentative
         H.2.1 ∈ D ∧ ¬independent Complex H D ∧ ¬isBasis Complex H D) := by
    obtain ⟨F, hF⟩ := _root_.AllAlgebraAndBasisHypotheses.1
    obtain ⟨positive0, negative0, positiveRange0, negativeRange0, _, _⟩ :=
      _root_.AllAlgebraAndBasisHypotheses.2.1
    let positive := FinalRefutationSupport.transportEigenbasis hF.2.2 1 positive0
    let negative := FinalRefutationSupport.transportEigenbasis hF.2.2 (-1) negative0
    have positiveRange : Set.range (fun i => (positive i : A)) =
        {basis 1, basis u, basis v, a, basis h + basis h⁻¹} := by
      simpa only [positive, FinalRefutationSupport.transportEigenbasis_val] using positiveRange0
    have negativeRange : Set.range (fun i => (negative i : A)) = {basis h - basis h⁻¹} := by
      simpa only [negative, FinalRefutationSupport.transportEigenbasis_val] using negativeRange0
    refine ⟨F, hF, positive, negative, positiveRange, negativeRange, ?_⟩
    intro degreeZero allEven H choicesD
    let family := ThroughStringWitness.completeThroughStringFamily Complex A F
      (Fin 5) (Fin 1) positive negative
      (fun i => ⟨0, allEven (positive i : A)⟩)
      (fun i => ⟨0, allEven (negative i : A)⟩)
    have witness := (_root_.DecoratedThroughStringWithZeroBubble F hF positive negative
      positiveRange negativeRange).2.2 family
    have zeroMember : H.2.1 ∈ choicesD family :=
      FinalRefutationSupport.zeroMember_of_witness witness
    have failures := zeroInDecoratedSet Complex H (choicesD family) zeroMember
    exact ⟨family, zeroMember, failures.1, failures.2⟩
  refine ⟨counterexample, ?_⟩
  intro universalBasis
  obtain ⟨F, hF, positive, negative, positiveRange, negativeRange, witness⟩ := counterexample
  let degreeZero : F.1 0 = ⊤ :=
    Eq.trans (congrFun hF.1 (0 : ZMod 2)) data.2.2.2.2.2.2.1
  let allEven (x : A) : x ∈ F.1 0 :=
    Eq.mpr (congrArg (fun S : Submodule Complex A => x ∈ S) degreeZero) Submodule.mem_top
  obtain ⟨family, _, _, notBasis⟩ := witness
  exact notBasis (universalBasis Complex A F (Fin 5) (Fin 1) positive negative
    (fun i => ⟨0, allEven (positive i : A)⟩)
    (fun i => ⟨0, allEven (negative i : A)⟩) 1 1 family)

#print axioms RefutationCandidate
