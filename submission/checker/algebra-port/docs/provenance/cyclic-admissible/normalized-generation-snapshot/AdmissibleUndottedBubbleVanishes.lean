import BrauerCounterexample.AllAlgebraAndBasisHypotheses
import BrauerCounterexample.CyclicTokenClosure
import BrauerCounterexample.RightTokenClosure
import BrauerCounterexample.ComplexS3GroupAlgebraData



set_option maxHeartbeats 2000000 in
private theorem undottedClosureVanishesOnCommutatorSpan
    (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (purelyEven : F.1 1 = ⊥)
    (a : A) (ha : a ∈ Submodule.span K {c : A | ∃ x y : A, c = x * y - y * x}) :
    let β := (_root_.RightTokenClosure K A F purelyEven).1
    let apply := (_root_.AffineFrobeniusBrauerPresentation K A F).1
    let zero := apply (.inr (.inl (.inl (0, 0)))) (fun j => Fin.elim0 j)
    β 0 a = zero := by
  exact (_root_.CyclicTokenClosure K A F purelyEven 0).2.2 a ha

set_option maxHeartbeats 2000000 in
theorem AdmissibleUndottedBubbleVanishes : (
let bubbleVanishes (K : Type) (A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (purelyEven : F.1 1 = ⊥) (a : A) : Prop :=
  let β := (_root_.RightTokenClosure K A F purelyEven).1
  let apply := (_root_.AffineFrobeniusBrauerPresentation K A F).1
  let zero := apply (.inr (.inl (.inl (0, 0)))) (fun j => Fin.elim0 j)
  β 0 a = zero
let G := Equiv.Perm (Fin 3)
let A := MonoidAlgebra Complex G
let data := _root_.ComplexS3GroupAlgebraData
let basis : Module.Basis G Complex A := data.2.1
let u : G := data.1.2.1
let v : G := data.1.2.2.1
let h : G := data.1.2.2.2
let a : A := data.2.2.1.1
let trace : LinearMap (RingHom.id Complex) A Complex := data.2.2.2.1.1
let star : Module.End Complex A := LinearEquiv.toLinearMap data.2.2.2.2.1.1
let grading : ZMod 2 → Submodule Complex A := data.2.2.2.2.2.1
∀ (F : _root_.SymmetricInvolutiveFrobeniusData Complex A)
  (hF : F.1 = grading ∧ F.2.1 = trace ∧ F.2.2.1 = star)
  (positive : Module.Basis (Fin 5) Complex (Module.End.eigenspace star (1 : Complex)))
  (negative : Module.Basis (Fin 1) Complex (Module.End.eigenspace star (-1 : Complex))),
  Set.range (fun i => (positive i : A)) = {basis 1, basis u, basis v, a, basis h + basis h⁻¹} →
  Set.range (fun i => (negative i : A)) = {basis h - basis h⁻¹} →
  let purelyEven : F.1 1 = ⊥ := Eq.trans (congrFun hF.1 (1 : ZMod 2)) data.2.2.2.2.2.2.2
  (a ∈ Set.range (fun i => (positive i : A)) ∧ Even (0 : Nat)) ∧ bubbleVanishes Complex A F purelyEven a
) :=
(by
  -- Xiao, §4, setup and Theorem 4.1, step 1. The given positive basis
  -- contains a by its range equality, and zero satisfies the even dot condition.
  intro bubbleVanishes G A data basis u v h a trace star grading F hF
    positive negative hpositive hnegative purelyEven
  have labelMem : a ∈ Set.range (fun i => (positive i : A)) := by
    rw [hpositive]
    exact Set.mem_insert_of_mem (basis 1) (Set.mem_insert_of_mem (basis u)
      (Set.mem_insert_of_mem (basis v) (Set.mem_insert a {basis h + basis h⁻¹})))
  refine ⟨⟨labelMem, ⟨0, rfl⟩⟩, ?_⟩
  -- Proposition 3.1, equation (7), supplies the explicit factors.
  let x : A := basis data.1.1 * basis h⁻¹
  let y : A := basis h
  have commutator : a = x * y - y * x :=
    _root_.AllAlgebraAndBasisHypotheses.2.2.2.2.2.2
  have inSpan : a ∈ Submodule.span Complex {c : A | ∃ x y : A, c = x * y - y * x} :=
    Submodule.subset_span (show a ∈ {c : A | ∃ x y : A, c = x * y - y * x}
      from ⟨x, y, commutator⟩)
  -- Use Lemma 2.1's proved span-vanishing clause for the manuscript's
  -- linearity and cyclicity calculation. The symbolic helper keeps the
  -- boundary (0, 0) quotient abstract during the concrete specialization.
  -- The degree-one vanishing proof from hF and the concrete grading
  -- certificate supplies the purely even hypothesis of Lemma 2.1.
  -- Samchuck-Schnarch, arXiv:2403.09103v2, Def. 4.3 (p. 20) and
  -- Conj. 4.4 (p. 21), allow this positive label with zero dots. The
  -- internal vanishing here gives the undotted bubble for the downstream
  -- zero member of D(1,1). The two-dot witness in docs/literature-errors.md
  -- uses the same commutator and gives the same defect in the printed claim.
  exact undottedClosureVanishesOnCommutatorSpan Complex A F purelyEven a inSpan)
