/- SOURCE FRAGMENT ONLY; not a standalone module or checked disproof.
Append to the full canonical source closure, whose only imports are Mathlib and
OMAStatements.S_arxiv_2403_09103. No support or final proof is invented here. -/

set_option maxHeartbeats 6000000 in
noncomputable def NativeConjecture44 : Prop :=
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
smallUniverseInstance

theorem nativeConjecture44_eq_public :
    NativeConjecture44 = OMA.S_arxiv_2403_09103.Conjecture44.{0,0,0,0} := by
  rfl


/- Append only after the actual credited refutation source and complete support.
The imported main occurs only under type_of%; its proof is never used. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_09103.main) :=
  fun universal =>
    (show ¬ NativeConjecture44 from
      _root_.RefutationOfThePrintedUniversalConjecture.2)
      (Eq.mpr nativeConjecture44_eq_public universal)
