import BrauerCounterexample.AffineFrobeniusBrauerPresentation
import BrauerCounterexample.RightTokenClosure
namespace CyclicTokenClosure

open AffineFrobeniusBrauerPresentation

private structure DiagramLaws {K A : Type*} [Field K]
    {H : (Nat × Nat) → Type*} (op : DiagramOperations K A H) : Prop where
  identity_stack {a b : Nat} (x : H (a, b)) : op.stack (op.identity a) x = x
  stack_identity {a b : Nat} (x : H (a, b)) : op.stack x (op.identity b) = x
  stack_assoc {a b c d : Nat} (x : H (a, b)) (y : H (b, c)) (z : H (c, d)) :
    op.stack (op.stack x y) z = op.stack x (op.stack y z)
  add_stack {a b c : Nat} (x y : H (a, b)) (z : H (b, c)) :
    op.stack (op.add x y) z = op.add (op.stack x z) (op.stack y z)
  stack_add {a b c : Nat} (x : H (a, b)) (y z : H (b, c)) :
    op.stack x (op.add y z) = op.add (op.stack x y) (op.stack x z)
  scale_stack {a b c : Nat} (k : K) (x : H (a, b)) (y : H (b, c)) :
    op.stack (op.scale k x) y = op.scale k (op.stack x y)
  stack_scale {a b c : Nat} (k : K) (x : H (a, b)) (y : H (b, c)) :
    op.stack x (op.scale k y) = op.scale k (op.stack x y)
  tensor_add (x : H (1, 1)) (y z : H (1, 1)) :
    op.tensor x (op.add y z) = op.add (op.tensor x y) (op.tensor x z)
  tensor_scale (k : K) (x y : H (1, 1)) :
    op.tensor x (op.scale k y) = op.scale k (op.tensor x y)
  even_stack (x y : H (1, 1)) :
    op.odd x = op.zero (1, 1) → op.odd y = op.zero (1, 1) →
    op.odd (op.stack x y) = op.zero (1, 1)
  add_assoc (x y z : H (0, 0)) : op.add (op.add x y) z = op.add x (op.add y z)
  add_comm (x y : H (0, 0)) : op.add x y = op.add y x
  add_zero (x : H (0, 0)) : op.add x (op.zero (0, 0)) = x
  add_neg (x : H (0, 0)) : op.add x (op.scale (-1) x) = op.zero (0, 0)
  scale_add (k : K) (x y : H (0, 0)) :
    op.scale k (op.add x y) = op.add (op.scale k x) (op.scale k y)
  add_scale (k l : K) (x : H (0, 0)) :
    op.scale (k + l) x = op.add (op.scale k x) (op.scale l x)
  mul_scale (k l : K) (x : H (0, 0)) : op.scale (k * l) x = op.scale k (op.scale l x)
  one_scale (x : H (0, 0)) : op.scale 1 x = x

private abbrev dotPower {K A : Type*} {H : (Nat × Nat) → Type*}
    (op : DiagramOperations K A H) (n : Nat) : H (1, 1) :=
  Nat.rec (op.identity 1) (fun _ previous => op.stack previous op.dot) n

private theorem rotate_token {K A : Type*} [Field K] {H : (Nat × Nat) → Type*}
    (op : DiagramOperations K A H) (laws : DiagramLaws op)
    (p t tStar : H (1, 1))
    (evenId : op.odd (op.identity 1) = op.zero (1, 1))
    (evenP : op.odd p = op.zero (1, 1))
    (evenT : op.odd t = op.zero (1, 1))
    (evenTStar : op.odd tStar = op.zero (1, 1))
    (interchange : ∀ (x y u v : H (1, 1)),
      op.odd x = op.zero (1, 1) → op.odd y = op.zero (1, 1) →
      op.odd u = op.zero (1, 1) → op.odd v = op.zero (1, 1) →
      op.stack (op.tensor x u) (op.tensor y v) = op.tensor (op.stack x y) (op.stack u v))
    (capSlide : op.stack (op.tensor (op.identity 1) t) op.cap =
      op.stack (op.tensor tStar (op.identity 1)) op.cap)
    (cupSlide : op.stack op.cup (op.tensor tStar (op.identity 1)) =
      op.stack op.cup (op.tensor (op.identity 1) t)) :
    op.stack (op.stack op.cup (op.tensor (op.identity 1) (op.stack p t))) op.cap =
    op.stack (op.stack op.cup (op.tensor (op.identity 1) (op.stack t p))) op.cap := by
  let i := op.identity 1
  let right (x : H (1, 1)) : H (2, 2) := op.tensor i x
  let left (x : H (1, 1)) : H (2, 2) := op.tensor x i
  have rightStack (x y : H (1, 1)) (hx : op.odd x = op.zero (1, 1))
      (hy : op.odd y = op.zero (1, 1)) :
      op.stack (right x) (right y) = right (op.stack x y) := by
    simpa only [right, laws.identity_stack] using interchange i i x y evenId evenId hx hy
  have exchange : op.stack (right p) (left tStar) = op.stack (left tStar) (right p) := by
    calc
      _ = op.tensor tStar p := by
        simpa only [left, right, laws.identity_stack, laws.stack_identity] using
          interchange i tStar p i evenId evenTStar evenP evenId
      _ = _ := by
        symm
        simpa only [left, right, laws.identity_stack, laws.stack_identity] using
          interchange tStar i i p evenTStar evenId evenId evenP
  change op.stack (op.stack op.cup (right (op.stack p t))) op.cap =
    op.stack (op.stack op.cup (right (op.stack t p))) op.cap
  -- Manuscript §2, step 3. The cap, exchange, and cup calculation is in
  -- the source quotient. The affine dots stay in the symbolic right-leg arrow p.
  rw [← rightStack p t evenP evenT, ← rightStack t p evenT evenP]
  calc
    _ = op.stack (op.stack op.cup (right p)) (op.stack (right t) op.cap) := by
      simp only [laws.stack_assoc]
    _ = op.stack (op.stack op.cup (right p)) (op.stack (left tStar) op.cap) := by
      rw [show op.stack (right t) op.cap = op.stack (left tStar) op.cap from capSlide]
    _ = op.stack (op.stack op.cup (op.stack (left tStar) (right p))) op.cap := by
      rw [← laws.stack_assoc, laws.stack_assoc op.cup (right p) (left tStar), exchange]
    _ = op.stack (op.stack (op.stack op.cup (left tStar)) (right p)) op.cap := by
      rw [laws.stack_assoc op.cup (left tStar) (right p)]
    _ = _ := by
      rw [show op.stack op.cup (left tStar) = op.stack op.cup (right t) from cupSlide,
        laws.stack_assoc op.cup (right t) (right p)]

private theorem of_relations {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {H : (Nat × Nat) → Type*} (op : DiagramOperations K A H) (laws : DiagramLaws op)
    (star : A → A) (starStar : Function.Involutive star) (β : Nat → A → H (0, 0))
    (formula : ∀ n a, β n a =
      op.stack (op.stack op.cup (op.tensor (op.identity 1) (op.stack (op.token a) (dotPower op n)))) op.cap)
    (linearToken : ∀ (k l : K) (a b : A),
      op.token (k • a + l • b) = op.add (op.scale k (op.token a)) (op.scale l (op.token b)))
    (mulToken : ∀ a b, op.stack (op.token b) (op.token a) = op.token (a * b))
    (capSlide : ∀ a, op.stack (op.tensor (op.token a) (op.identity 1)) op.cap =
      op.stack (op.tensor (op.identity 1) (op.token (star a))) op.cap)
    (cupSlide : ∀ a, op.stack op.cup (op.tensor (op.token a) (op.identity 1)) =
      op.stack op.cup (op.tensor (op.identity 1) (op.token (star a))))
    (commuteDot : ∀ a, op.stack (op.token a) op.dot = op.stack op.dot (op.token a))
    (evenId : op.odd (op.identity 1) = op.zero (1, 1))
    (evenToken : ∀ a, op.odd (op.token a) = op.zero (1, 1))
    (evenPower : ∀ n, op.odd (dotPower op n) = op.zero (1, 1))
    (interchange : ∀ (x y u v : H (1, 1)),
      op.odd x = op.zero (1, 1) → op.odd y = op.zero (1, 1) →
      op.odd u = op.zero (1, 1) → op.odd v = op.zero (1, 1) →
      op.stack (op.tensor x u) (op.tensor y v) = op.tensor (op.stack x y) (op.stack u v)) :
    ∀ n : Nat,
      (∀ (k l : K) (a b : A), β n (k • a + l • b) = op.add (op.scale k (β n a)) (op.scale l (β n b))) ∧
      (∀ a b : A, β n (a * b) = β n (b * a)) ∧
      (∀ c : A, c ∈ Submodule.span K {c : A | ∃ a b : A, c = a * b - b * a} → β n c = op.zero (0, 0)) := by
  -- Manuscript §2, step 1. Linearity in the token uses exactly four
  -- bilinear operations. The dot-power calculation is independent of that.
  have commutePower (a : A) (n : Nat) :
      op.stack (op.token a) (dotPower op n) = op.stack (dotPower op n) (op.token a) := by
    induction n with
    | zero => rw [show dotPower op 0 = op.identity 1 from rfl, laws.stack_identity, laws.identity_stack]
    | succ n ih =>
      change op.stack (op.token a) (op.stack (dotPower op n) op.dot) =
        op.stack (op.stack (dotPower op n) op.dot) (op.token a)
      rw [← laws.stack_assoc, ih, laws.stack_assoc, commuteDot, ← laws.stack_assoc]
  intro n
  have linear (k l : K) (a b : A) :
      β n (k • a + l • b) = op.add (op.scale k (β n a)) (op.scale l (β n b)) := by
    simp only [formula, linearToken, laws.add_stack, laws.stack_add, laws.tensor_add,
      laws.scale_stack, laws.stack_scale, laws.tensor_scale]
  -- Manuscript §2, step 2. Apply each bend to the starred label and
  -- use the involutivity in the supplied Frobenius data.
  have capRight (a : A) : op.stack (op.tensor (op.identity 1) (op.token a)) op.cap =
      op.stack (op.tensor (op.token (star a)) (op.identity 1)) op.cap := by
    simpa only [starStar a] using (capSlide (star a)).symm
  have cupRight (a : A) : op.stack op.cup (op.tensor (op.token (star a)) (op.identity 1)) =
      op.stack op.cup (op.tensor (op.identity 1) (op.token a)) := by
    simpa only [starStar a] using cupSlide (star a)
  have cyclic (a b : A) : β n (a * b) = β n (b * a) := by
    rw [formula, formula, ← mulToken a b, ← mulToken b a,
      laws.stack_assoc (op.token b) (op.token a), commutePower a n,
      ← laws.stack_assoc (op.token b) (dotPower op n),
      laws.stack_assoc (op.token a) (op.token b)]
    exact rotate_token op laws (op.stack (op.token b) (dotPower op n))
      (op.token a) (op.token (star a)) evenId (laws.even_stack _ _ (evenToken b) (evenPower n))
      (evenToken a) (evenToken (star a)) interchange (capRight a) (cupRight a)
  refine ⟨linear, cyclic, ?_⟩
  -- Manuscript §2, step 4. The presented zero, addition, and scale
  -- are definitionally the operations of this local module on Hom(0,0).
  letI : AddCommGroup (H (0, 0)) :=
    op.addCommGroup (0, 0) laws.add_assoc laws.add_comm laws.add_zero laws.add_neg
  letI : Module K (H (0, 0)) :=
    op.module (0, 0) laws.add_assoc laws.add_comm laws.add_zero laws.add_neg
      laws.scale_add laws.add_scale laws.mul_scale laws.one_scale
  have linear' (k l : K) (a b : A) :
      β n (k • a + l • b) = k • β n a + l • β n b := linear k l a b
  let βLinear : A →ₗ[K] H (0, 0) :=
    { toFun := β n
      map_add' := fun a b => by simpa only [one_smul] using linear' 1 1 a b
      map_smul' := fun k a => by simpa only [smul_zero, add_zero, zero_smul, RingHom.id_apply]
        using linear' k 0 a 0 }
  have spanInKernel : Submodule.span K {c : A | ∃ a b : A, c = a * b - b * a} ≤ βLinear.ker :=
    Submodule.span_le.mpr (fun _ ⟨a, b, h⟩ => by
      rw [h, LinearMap.mem_ker, LinearMap.map_sub]
      exact sub_eq_zero.mpr (cyclic a b))
  exact fun _ hc => LinearMap.mem_ker.mp (spanInKernel hc)

end CyclicTokenClosure
