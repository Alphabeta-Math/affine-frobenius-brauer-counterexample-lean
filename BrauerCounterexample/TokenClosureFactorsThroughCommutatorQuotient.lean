import BrauerCounterexample.CyclicTokenClosure
import BrauerCounterexample.RightTokenClosure
import BrauerCounterexample.AffineFrobeniusBrauerPresentation

set_option maxHeartbeats 2000000

/- The manuscript's §6 states the factorization as a consequence of Lemma 2.1.
Here the vector-space quotient universal property supplies the linear lift,
and surjectivity of the quotient projection gives uniqueness on representatives. -/
private theorem descend
    {K A E : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup E] [Module K E] (S : Submodule K A) (f : A → E)
    (linear : ∀ (k l : K) (a b : A), f (k • a + l • b) = k • f a + l • f b)
    (vanishes : ∀ c ∈ S, f c = 0) :
    ∃! d : (A ⧸ S) → E,
      (∀ a, d (S.mkQ a) = f a) ∧
      (∀ (k l : K) (x y : A ⧸ S), d (k • x + l • y) = k • d x + l • d y) := by
  let φ : A →ₗ[K] E :=
    { toFun := f
      map_add' := fun a b => by simpa only [one_smul] using linear 1 1 a b
      map_smul' := fun k a => by
        simpa only [smul_zero, add_zero, zero_smul, RingHom.id_apply] using linear k 0 a 0 }
  have ker : S ≤ LinearMap.ker φ := fun c hc => LinearMap.mem_ker.mpr (vanishes c hc)
  let d := S.liftQ φ ker
  have onRep (a : A) : d (S.mkQ a) = f a :=
    DFunLike.congr_fun (S.liftQ_mkQ φ ker) a
  refine ⟨d, ⟨onRep, ?_⟩, ?_⟩
  · intro k l x y
    rw [map_add, map_smul, map_smul]
  · intro g hg
    funext x
    obtain ⟨a, rfl⟩ := S.mkQ_surjective x
    exact (hg.1 a).trans (onRep a).symm

/- Lift the vector-space rules at the unit boundary using the presentation's
descent, validity and representative certificates. The module glued to the
closure proof uses the endpoint's zero, addition and scalar multiplication. -/
private theorem unitLinearLaws (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) :
    let op := (_root_.AffineFrobeniusBrauerPresentation K A F).1
    let zero := op (.inr (.inl (.inl (0, 0)))) (fun j => Fin.elim0 j)
    let E := type_of% zero
    let add (x y : E) : E :=
      op (.inr (.inl (.inr (.inr (.inl (0, 0))))))
        (Fin.cases x (Fin.cases y (fun j => Fin.elim0 j)))
    let scale (k : K) (x : E) : E :=
      op (.inr (.inl (.inr (.inl ((0, 0), k))))) (Fin.cases x (fun j => Fin.elim0 j))
    (∀ x y z, add (add x y) z = add x (add y z)) ∧
    (∀ x y, add x y = add y x) ∧
    (∀ x, add x zero = x) ∧
    (∀ x, add x (scale (-1) x) = zero) ∧
    (∀ k x y, scale k (add x y) = add (scale k x) (scale k y)) ∧
    (∀ k l x, scale (k + l) x = add (scale k x) (scale l x)) ∧
    (∀ k l x, scale (k * l) x = scale k (scale l x)) ∧
    (∀ x, scale 1 x = x) := by
  intro op zero E add scale
  let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
  let R := type_of% (Quotient.out (show Quotient _ from zero))
  let mk (x : R) : E := Quotient.mk _ x
  -- The right side of each descent certificate names the raw constructor.
  let rawNode {x : E} {r : R} (_ : x = mk r) : R := r
  let rawZero : R :=
    rawNode (presentation.2.down.1 (.inr (.inl (.inl (0, 0)))) (fun j => Fin.elim0 j))
  let rawAdd (x y : R) : R :=
    rawNode (presentation.2.down.1 (.inr (.inl (.inr (.inr (.inl (0, 0))))))
      (Fin.cases x (Fin.cases y (fun j => Fin.elim0 j))))
  let rawScale (k : K) (x : R) : R :=
    rawNode (presentation.2.down.1 (.inr (.inl (.inr (.inl ((0, 0), k)))))
      (Fin.cases x (fun j => Fin.elim0 j)))
  have surj : Function.Surjective mk := presentation.2.down.2.2.2.1 (0, 0)
  have mapZero : mk rawZero = zero := by
    refine (presentation.2.down.1 (.inr (.inl (.inl (0, 0))))
      (fun j => Fin.elim0 j)).symm.trans ?_
    apply congrArg (op (.inr (.inl (.inl (0, 0)))))
    exact funext (fun j => Fin.elim0 j)
  have mapAdd (x y : R) : mk (rawAdd x y) = add (mk x) (mk y) := by
    refine (presentation.2.down.1 (.inr (.inl (.inr (.inr (.inl (0, 0))))))
      (Fin.cases x (Fin.cases y (fun j => Fin.elim0 j)))).symm.trans ?_
    apply congrArg (op (.inr (.inl (.inr (.inr (.inl (0, 0)))))))
    exact funext (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))
  have mapScale (k : K) (x : R) : mk (rawScale k x) = scale k (mk x) := by
    refine (presentation.2.down.1 (.inr (.inl (.inr (.inl ((0, 0), k)))))
      (Fin.cases x (fun j => Fin.elim0 j))).symm.trans ?_
    apply congrArg (op (.inr (.inl (.inr (.inl ((0, 0), k))))))
    exact funext (Fin.cases rfl (fun j => Fin.elim0 j))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    obtain ⟨x, rfl⟩ := surj x
    obtain ⟨y, rfl⟩ := surj y
    obtain ⟨z, rfl⟩ := surj z
    simp only [← mapAdd]
    exact presentation.2.down.2.1 ⟨(0, 0), rawAdd (rawAdd x y) z, rawAdd x (rawAdd y z)⟩
      ⟨_, List.mem_of_getElem? (i := 0) rfl, ⟨⟨(0, 0), x, y, z⟩, rfl⟩⟩
  · intro x y
    obtain ⟨x, rfl⟩ := surj x
    obtain ⟨y, rfl⟩ := surj y
    simp only [← mapAdd]
    exact presentation.2.down.2.1 ⟨(0, 0), rawAdd x y, rawAdd y x⟩
      ⟨_, List.mem_of_getElem? (i := 1) rfl, ⟨⟨(0, 0), x, y⟩, rfl⟩⟩
  · intro x
    obtain ⟨x, rfl⟩ := surj x
    simp only [← mapZero, ← mapAdd]
    exact presentation.2.down.2.1 ⟨(0, 0), rawAdd x rawZero, x⟩
      ⟨_, List.mem_of_getElem? (i := 2) rfl, ⟨⟨(0, 0), x⟩, rfl⟩⟩
  · intro x
    obtain ⟨x, rfl⟩ := surj x
    simp only [← mapZero, ← mapAdd, ← mapScale]
    exact presentation.2.down.2.1 ⟨(0, 0), rawAdd x (rawScale (-1) x), rawZero⟩
      ⟨_, List.mem_of_getElem? (i := 3) rfl, ⟨⟨(0, 0), x⟩, rfl⟩⟩
  · intro k x y
    obtain ⟨x, rfl⟩ := surj x
    obtain ⟨y, rfl⟩ := surj y
    simp only [← mapAdd, ← mapScale]
    exact presentation.2.down.2.1
      ⟨(0, 0), rawScale k (rawAdd x y), rawAdd (rawScale k x) (rawScale k y)⟩
      ⟨_, List.mem_of_getElem? (i := 9) rfl, ⟨⟨k, ⟨(0, 0), x, y⟩⟩, rfl⟩⟩
  · intro k l x
    obtain ⟨x, rfl⟩ := surj x
    simp only [← mapAdd, ← mapScale]
    exact presentation.2.down.2.1
      ⟨(0, 0), rawScale (k + l) x, rawAdd (rawScale k x) (rawScale l x)⟩
      ⟨_, List.mem_of_getElem? (i := 8) rfl, ⟨⟨k, l, ⟨(0, 0), x⟩⟩, rfl⟩⟩
  · intro k l x
    obtain ⟨x, rfl⟩ := surj x
    simp only [← mapScale]
    exact presentation.2.down.2.1 ⟨(0, 0), rawScale (k * l) x, rawScale k (rawScale l x)⟩
      ⟨_, List.mem_of_getElem? (i := 7) rfl, ⟨⟨k, l, ⟨(0, 0), x⟩⟩, rfl⟩⟩
  · intro x
    obtain ⟨x, rfl⟩ := surj x
    simp only [← mapScale]
    exact presentation.2.down.2.1 ⟨(0, 0), rawScale 1 x, x⟩
      ⟨_, List.mem_of_getElem? (i := 4) rfl, ⟨⟨(0, 0), x⟩, rfl⟩⟩

theorem TokenClosureFactorsThroughCommutatorQuotient : (
∀ (K : Type*) (A : Type*) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
  (F : _root_.SymmetricInvolutiveFrobeniusData K A)
  (purelyEven : F.1 1 = ⊥),
  let β := (_root_.RightTokenClosure K A F purelyEven).1
  let apply := (_root_.AffineFrobeniusBrauerPresentation K A F).1
  let zero := apply (.inr (.inl (.inl (0, 0)))) (fun j => _root_.Fin.elim0 j)
  let EndUnit := type_of% zero
  let add (f g : EndUnit) : EndUnit :=
    apply (.inr (.inl (.inr (.inr (.inl (0, 0))))))
      (_root_.Fin.cases f (_root_.Fin.cases g (fun j => _root_.Fin.elim0 j)))
  let scale (k : K) (f : EndUnit) : EndUnit :=
    apply (.inr (.inl (.inr (.inl ((0, 0), k)))))
      (_root_.Fin.cases f (fun j => _root_.Fin.elim0 j))
  let commutators := _root_.Submodule.span K {c : A | ∃ a b : A, c = a * b - b * a}
  let Cocenter := _root_.HasQuotient.Quotient A commutators
  ∀ n : _root_.Nat,
    ∃! descend : Cocenter → EndUnit,
      (∀ a : A, descend (_root_.Submodule.mkQ commutators a) = β n a) ∧
      (∀ (k l : K) (x y : Cocenter),
        descend (k • x + l • y) = add (scale k (descend x)) (scale l (descend y)))
) :=
(by
  intro K A _ _ _ F purelyEven β apply zero EndUnit add scale commutators Cocenter n
  -- Manuscript §6 uses Lemma 2.1, steps 1–4, on the actual right-token
  -- closure. The first and third conjuncts give linearity and vanishing
  -- on the commutator span, with purelyEven supplied here.
  -- The kernel is relevant to Samchuck-Schnarch's arXiv:2403.09103v2
  -- Conjecture 4.4 (p. 21). Definition 4.3 permits the undotted bubble
  -- labelled (12) − (23) in the manuscript's positive C[S3] eigenbasis.
  -- This commutator gives an admitted zero in the manuscript's (1,1)
  -- example. The factorization leaves the proposed basis repair open.
  have cyclic := _root_.CyclicTokenClosure K A F purelyEven n
  obtain ⟨assoc, comm, rightZero, rightNeg, scaleAdd, addScale, mulScale, oneScale⟩ :=
    unitLinearLaws K A F
  letI : AddCommGroup EndUnit :=
    letI : Zero EndUnit := ⟨zero⟩
    letI : Add EndUnit := ⟨add⟩
    letI : Neg EndUnit := ⟨scale (-1)⟩
    { AddGroup.ofRightAxioms assoc rightZero rightNeg with add_comm := comm }
  letI : Module K EndUnit :=
    letI : SMul K EndUnit := ⟨scale⟩
    Module.ofMinimalAxioms scaleAdd addScale mulScale oneScale
  exact descend commutators (β n) cyclic.1 cyclic.2.2)
