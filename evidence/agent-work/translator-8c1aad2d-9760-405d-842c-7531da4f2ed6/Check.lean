import Prerequisite
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Group.End
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Group.Even

set_option maxHeartbeats 1000000

#eval IO.eprintln "Imports loaded"

noncomputable def ComplexS3GroupAlgebraData : (let G := Equiv.Perm (Fin 3)
let A := MonoidAlgebra Complex G
Σ permutations : G × G × G × G,
  Σ basis : Module.Basis G Complex A,
    {a : A // a = basis permutations.1 - basis permutations.2.1} ×
    {τ : A →ₗ[Complex] Complex // ∀ z : A, τ z = MonoidAlgebra.coeff z (1 : G)} ×
    {star : A ≃ₗ[Complex] A // ∀ (z : A) (g : G),
      MonoidAlgebra.coeff (star z) g = MonoidAlgebra.coeff z g⁻¹} ×
    {grading : ZMod 2 → Submodule Complex A // grading 0 = ⊤ ∧ grading 1 = ⊥}) :=
(let G := Equiv.Perm (Fin 3)
let A := MonoidAlgebra Complex G
let t : G := Equiv.swap 0 1
let u : G := Equiv.swap 1 2
let v : G := Equiv.swap 0 2
let h : G := t * u
let basis : Module.Basis G Complex A := MonoidAlgebra.basis G Complex
let a : A := basis t - basis u
let τ : A →ₗ[Complex] Complex :=
  (Finsupp.lapply (R := Complex) (1 : G)).comp
    (MonoidAlgebra.coeffLinearEquiv Complex).toLinearMap
let star : A ≃ₗ[Complex] A :=
  MonoidAlgebra.mapDomainLinearEquiv Complex Complex (Equiv.inv G)
let grading : ZMod 2 → Submodule Complex A := fun degree =>
  if degree = 0 then ⊤ else ⊥
⟨(t, u, v, h), basis,
  ⟨a, show a = basis t - basis u from rfl⟩,
  ⟨τ, show ∀ z : A, τ z = MonoidAlgebra.coeff z (1 : G) from fun _ => rfl⟩,
  ⟨star, show ∀ (z : A) (g : G),
    MonoidAlgebra.coeff (star z) g = MonoidAlgebra.coeff z g⁻¹ from
      fun z g => Finsupp.equivMapDomain_apply (Equiv.inv G) (MonoidAlgebra.coeff z) g⟩,
  ⟨grading, show grading 0 = ⊤ ∧ grading 1 = ⊥ from by
    constructor
    · exact ite_eq_left rfl
    · exact ite_eq_right (by decide)⟩⟩)

section
variable (rightTokenClosure :
∀ (K : Type) (A : Type) [Field K] [Ring A] [Algebra K A]
  (F : _root_.SymmetricInvolutiveFrobeniusData K A)
  (_purelyEven : F.1 1 = ⊥),
  let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
  let apply := presentation.1
  let zero (b : Nat × Nat) := apply (.inr (.inl (.inl b))) (fun j => Fin.elim0 j)
  let Hom : Nat × Nat → Type _ := fun b => type_of% (zero b)
  let identity (n : Nat) : Hom (n, n) :=
    apply (.inl (.inl n)) (fun j => Fin.elim0 j)
  let cup : Hom (0, 2) :=
    apply (.inl (.inr (.inl 0))) (fun j => Fin.elim0 j)
  let cap : Hom (2, 0) :=
    apply (.inl (.inr (.inl 1))) (fun j => Fin.elim0 j)
  let dot : Hom (1, 1) :=
    apply (.inl (.inr (.inl 3))) (fun j => Fin.elim0 j)
  let token (a : A) : Hom (1, 1) :=
    apply (.inl (.inr (.inr a))) (fun j => Fin.elim0 j)
  let add {b : Nat × Nat} (f g : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inr (.inl b)))))
      (Fin.cases f (Fin.cases g (fun j => Fin.elim0 j)))
  let scale {b : Nat × Nat} (k : K) (f : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inl (b, k))))) (Fin.cases f (fun j => Fin.elim0 j))
  let odd {b : Nat × Nat} (f : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inr (.inr b))))) (Fin.cases f (fun j => Fin.elim0 j))
  let stack {a b c : Nat} (lower : Hom (a, b)) (upper : Hom (b, c)) : Hom (a, c) :=
    apply (.inr (.inr (.inl (a, b, c))))
      (Fin.cases lower (Fin.cases upper (fun j => Fin.elim0 j)))
  let tensor {a b c d : Nat} (left : Hom (a, b)) (right : Hom (c, d)) : Hom (a + c, b + d) :=
    apply (.inr (.inr (.inr ((a, b), (c, d)))))
      (Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)))
  let dotPower (n : Nat) : Hom (1, 1) :=
    Nat.rec (identity 1) (fun _ previous => stack previous dot) n
  let diagramClosure (n : Nat) (a : A) : Hom (0, 0) :=
    stack (stack cup (tensor (identity 1) (stack (token a) (dotPower n)))) cap
  { closure : Nat → A → Hom (0, 0) //
    (∀ (n : Nat) (a : A), closure n a = diagramClosure n a) ∧
      (∀ (k l : K) (a b : A), token (k • a + l • b) = add (scale k (token a)) (scale l (token b))) ∧
      token 1 = identity 1 ∧
      (∀ a b : A, stack (token b) (token a) = token (a * b)) ∧
      (∀ a : A, stack (tensor (token a) (identity 1)) cap =
        stack (tensor (identity 1) (token (F.2.2.1 a))) cap) ∧
      (∀ a : A, stack cup (tensor (token a) (identity 1)) =
        stack cup (tensor (identity 1) (token (F.2.2.1 a)))) ∧
      (∀ a : A, stack (token a) dot = stack dot (token a)) ∧
      (∀ n : Nat, odd (identity n) = zero (n, n)) ∧
      odd cup = zero (0, 2) ∧ odd cap = zero (2, 0) ∧ odd dot = zero (1, 1) ∧
      (∀ a : A, odd (token a) = zero (1, 1)) ∧
      (∀ n : Nat, odd (dotPower n) = zero (1, 1)) ∧
      (∀ (n : Nat) (a : A), odd (closure n a) = zero (0, 0)) ∧
      (∀ (a b c d e f : Nat) (x : Hom (a, b)) (y : Hom (b, c))
        (u : Hom (d, e)) (v : Hom (e, f)),
        odd x = zero (a, b) → odd y = zero (b, c) →
        odd u = zero (d, e) → odd v = zero (e, f) →
        stack (tensor x u) (tensor y v) = tensor (stack x y) (stack u v)) })
local notation "_root_.RightTokenClosure" => rightTokenClosure


#eval IO.eprintln "Prerequisite signatures elaborated"

def AdmissibleUndottedBubbleVanishes : Prop :=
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

#print axioms AdmissibleUndottedBubbleVanishes
end
