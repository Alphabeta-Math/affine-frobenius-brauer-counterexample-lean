import BrauerCounterexample.RightTokenClosure
import BrauerCounterexample.AffineFrobeniusBrauerPresentation

set_option maxHeartbeats 2000000

namespace CyclicTokenClosure

/-
Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture,
p. 2, Lemma 2.1, numbered proof steps 1–4. The registered RightTokenClosure
supplies the exact right-leg closure, source equations and even interchange.
The presentation's descent and equation certificates supply the remaining laws.

The cap–exchange–cup argument adapts CategoryTheory.RawMonoidal.bubble_cyclic
in the audited PresentedCore.lean at b79466287cd5dae6cd03293ff11aa8d2b8848d19.
It is checked here on the full presentation's operations, with the bend
equations and all evenness hypotheses explicit. The prototype's left-leg
closure and its separate linearized quotient are specific to that prototype.
The kernel argument uses Mathlib's Submodule.span_le on the actual unit Hom.

Literature defect addressed downstream: Samchuck-Schnarch, arXiv:2403.09103v2,
Definition 4.3 (p. 20) and Conjecture 4.4 (p. 21), propose a universal basis
containing the admissible decorated diagrams. With the manuscript's full
C[S3] eigenspace bases, the permitted label (12) − (23) is a commutator.
The vanishing below applies to its undotted closure and to the two-dot
version in docs/literature-errors.md. The resulting decorated (1,1) zero
member refutes the printed conjecture. Lemma 2.1 retains its original scope.
-/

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
  have idLeft (x : H (1, 1)) : op.stack i x = x := laws.identity_stack x
  have idRight (x : H (1, 1)) : op.stack x i = x := laws.stack_identity x
  have rightStack (x y : H (1, 1)) (hx : op.odd x = op.zero (1, 1))
      (hy : op.odd y = op.zero (1, 1)) :
      op.stack (right x) (right y) = right (op.stack x y) := by
    simpa only [right, idLeft] using interchange i i x y evenId evenId hx hy
  have exchange : op.stack (right p) (left tStar) = op.stack (left tStar) (right p) := by
    calc
      _ = op.tensor tStar p := by
        simpa only [left, right, idLeft, idRight] using
          interchange i tStar p i evenId evenTStar evenP evenId
      _ = _ := by
        symm
        simpa only [left, right, idLeft, idRight] using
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
      map_smul' := fun k a => by
        simpa only [smul_zero, add_zero, zero_smul, RingHom.id_apply] using linear' k 0 a 0 }
  have spanInKernel : Submodule.span K {c : A | ∃ a b : A, c = a * b - b * a} ≤ βLinear.ker :=
    Submodule.span_le.mpr (fun _ ⟨a, b, h⟩ => by
      rw [h]
      change a * b - b * a ∈ βLinear.ker
      apply LinearMap.mem_ker.mpr
      rw [LinearMap.map_sub]
      exact sub_eq_zero.mpr (cyclic a b))
  exact fun _ hc => LinearMap.mem_ker.mp (spanInKernel hc)

end CyclicTokenClosure

namespace CyclicTokenClosure

open AffineFrobeniusBrauerPresentation

private def equation {T : (Nat × Nat) → Type*} {b : Nat × Nat} (f g : T b) :
    Σ b : Nat × Nat, T b × T b := ⟨b, f, g⟩

private theorem member_of_rule {B Arg : Type*} {T : B → Type*}
    {rules : List (Set (Σ b : B, T b × T b))}
    {i : Nat} {family : Arg → Σ b : B, T b × T b}
    (h : rules[i]? = some (Set.range family)) (arg : Arg) :
    family arg ∈ {e | ∃ rule ∈ rules, e ∈ rule} :=
  ⟨Set.range family, List.mem_of_getElem? h, ⟨arg, rfl⟩⟩

-- The numbered families here are the existing vector space, strict category,
-- bilinearity and grading equations of AffineFrobeniusBrauerPresentation.
private structure RuleFamilies {K A : Type*} [Field K]
    {Raw : (Nat × Nat) → Type*} (raw : DiagramOperations K A Raw)
    (rules : List (Set (Σ b : Nat × Nat, Raw b × Raw b))) : Prop where
  addAssoc : rules[0]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b × Raw b × Raw b) =>
        match args with
        | ⟨b, f, g, h⟩ => equation (raw.add (raw.add f g) h)
            (raw.add f (raw.add g h))))
  addComm : rules[1]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b × Raw b) =>
        match args with
        | ⟨b, f, g⟩ => equation (raw.add f g)
            (raw.add g f)))
  addZero : rules[2]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
        match args with
        | ⟨b, f⟩ => equation (raw.add f (raw.zero b))
            f))
  addNeg : rules[3]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
        match args with
        | ⟨b, f⟩ => equation (raw.add f (raw.scale (-1) f))
            (raw.zero b)))
  oneScale : rules[4]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
        match args with
        | ⟨b, f⟩ => equation (raw.scale 1 f)
            f))
  scaleZero : rules[6]? = some (Set.range (fun (args : K × (Σ b : (Nat × Nat), Raw b)) =>
        match args with
        | ⟨k, ⟨b, f⟩⟩ => equation (raw.scale k (raw.zero b))
            (raw.zero b)))
  mulScale : rules[7]? = some (Set.range (fun (args : K × K × (Σ b : (Nat × Nat), Raw b)) =>
        match args with
        | ⟨k, l, ⟨b, f⟩⟩ => equation (raw.scale (k * l) f)
            (raw.scale k (raw.scale l f))))
  addScale : rules[8]? = some (Set.range (fun (args : K × K × (Σ b : (Nat × Nat), Raw b)) =>
        match args with
        | ⟨k, l, ⟨b, f⟩⟩ => equation (raw.scale (k + l) f)
            (raw.add (raw.scale k f) (raw.scale l f))))
  scaleAdd : rules[9]? = some (Set.range (fun (args : K × (Σ b : (Nat × Nat), Raw b × Raw b)) =>
        match args with
        | ⟨k, ⟨b, f, g⟩⟩ => equation (raw.scale k (raw.add f g))
            (raw.add (raw.scale k f) (raw.scale k g))))
  identityStack : rules[14]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
        match args with
        | ⟨⟨a, b⟩, f⟩ => equation (raw.stack (raw.identity a) f)
            f))
  stackIdentity : rules[15]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
        match args with
        | ⟨⟨a, b⟩, f⟩ => equation (raw.stack f (raw.identity b))
            f))
  stackAssoc : rules[16]? = some (Set.range (fun (args : Σ a b c d : Nat, Raw (a, b) × Raw (b, c) × Raw (c, d)) =>
        match args with
        | ⟨a, b, c, d, f, g, h⟩ => equation (raw.stack (raw.stack f g) h)
            (raw.stack f (raw.stack g h))))
  addStack : rules[23]? = some (Set.range (fun (args : Σ a b c : Nat, Raw (a, b) × Raw (a, b) × Raw (b, c)) =>
        match args with
        | ⟨a, b, c, f, f', g⟩ => equation (raw.stack (raw.add f f') g)
            (raw.add (raw.stack f g) (raw.stack f' g))))
  stackAdd : rules[24]? = some (Set.range (fun (args : Σ a b c : Nat, Raw (a, b) × Raw (b, c) × Raw (b, c)) =>
        match args with
        | ⟨a, b, c, f, g, g'⟩ => equation (raw.stack f (raw.add g g'))
            (raw.add (raw.stack f g) (raw.stack f g'))))
  scaleStack : rules[25]? = some (Set.range (fun (args : Σ a b c : Nat, K × Raw (a, b) × Raw (b, c)) =>
        match args with
        | ⟨a, b, c, k, f, g⟩ => equation (raw.stack (raw.scale k f) g)
            (raw.scale k (raw.stack f g))))
  stackScale : rules[26]? = some (Set.range (fun (args : Σ a b c : Nat, K × Raw (a, b) × Raw (b, c)) =>
        match args with
        | ⟨a, b, c, k, f, g⟩ => equation (raw.stack f (raw.scale k g))
            (raw.scale k (raw.stack f g))))
  oddStackParts : rules[27]? = some (Set.range (fun (args : Σ a b c : Nat, Bool × Bool × Raw (a, b) × Raw (b, c)) =>
        match args with
        | ⟨a, b, c, p, q, f, g⟩ => equation (raw.odd (raw.stack (raw.part p f) (raw.part q g)))
            (if Bool.xor p q then (raw.stack (raw.part p f) (raw.part q g)) else (raw.zero (a, c)))))
  tensorAdd : rules[31]? = some (Set.range (fun (args : Σ a b c d : Nat, Raw (a, b) × Raw (c, d) × Raw (c, d)) =>
        match args with
        | ⟨a, b, c, d, f, g, g'⟩ => equation (raw.tensor f (raw.add g g'))
            (raw.add (raw.tensor f g) (raw.tensor f g'))))
  tensorScale : rules[33]? = some (Set.range (fun (args : Σ a b c d : Nat, K × Raw (a, b) × Raw (c, d)) =>
        match args with
        | ⟨a, b, c, d, k, f, g⟩ => equation (raw.tensor f (raw.scale k g))
            (raw.scale k (raw.tensor f g))))

private theorem laws_of_families {K A : Type*} [Field K] {Raw H : (Nat × Nat) → Type*}
    {raw : DiagramOperations K A Raw} {op : DiagramOperations K A H}
    {diagram : ∀ {b}, Raw b → H b} {rules : List (Set (Σ b : Nat × Nat, Raw b × Raw b))}
    (P : RuleProjection raw op diagram {e | ∃ family ∈ rules, e ∈ family})
    (checks : RuleFamilies raw rules) : DiagramLaws op := by
  refine
    { identity_stack := ?_
      stack_identity := ?_
      stack_assoc := ?_
      add_stack := ?_
      stack_add := ?_
      scale_stack := ?_
      stack_scale := ?_
      tensor_add := ?_
      tensor_scale := ?_
      even_stack := ?_
      add_assoc := ?_
      add_comm := ?_
      add_zero := ?_
      add_neg := ?_
      scale_add := ?_
      add_scale := ?_
      mul_scale := ?_
      one_scale := ?_ }
  · intro a b x
    exact P.identity_stack a b (fun f => member_of_rule checks.identityStack ⟨(a, b), f⟩) x
  · intro a b x
    exact P.stack_identity a b (fun f => member_of_rule checks.stackIdentity ⟨(a, b), f⟩) x
  · intro a b c d x y z
    exact P.stack_assoc a b c d
      (fun f g h => member_of_rule checks.stackAssoc ⟨a, b, c, d, f, g, h⟩) x y z
  · intro a b c x y z
    exact P.add_stack a b c (fun f g h => member_of_rule checks.addStack ⟨a, b, c, f, g, h⟩) x y z
  · intro a b c x y z
    exact P.stack_add a b c (fun f g h => member_of_rule checks.stackAdd ⟨a, b, c, f, g, h⟩) x y z
  · intro a b c k x y
    exact P.scale_stack a b c k (fun f g => member_of_rule checks.scaleStack ⟨a, b, c, k, f, g⟩) x y
  · intro a b c k x y
    exact P.stack_scale a b c k (fun f g => member_of_rule checks.stackScale ⟨a, b, c, k, f, g⟩) x y
  · intro x y z
    exact P.tensor_add 1 1 1 1
      (fun f g h => member_of_rule checks.tensorAdd ⟨1, 1, 1, 1, f, g, h⟩) x y z
  · intro k x y
    exact P.tensor_scale 1 1 1 1 k
      (fun f g => member_of_rule checks.tensorScale ⟨1, 1, 1, 1, k, f, g⟩) x y
  · intro x y hx hy
    have evenPart (f : H (1, 1)) (hf : op.odd f = op.zero (1, 1)) : op.part false f = f := by
      change op.add f (op.scale (-1) (op.odd f)) = f
      have scaleZero := P.scale_zero (-1) (1, 1)
        (member_of_rule checks.scaleZero (-1, ⟨(1, 1), raw.zero (1, 1)⟩))
      rw [hf, scaleZero]
      exact P.add_zero (1, 1) (fun g => member_of_rule checks.addZero ⟨(1, 1), g⟩) f
    have h := P.odd_stack_parts 1 1 1 false false
      (fun f g => member_of_rule checks.oddStackParts ⟨1, 1, 1, false, false, f, g⟩) x y
    rw [evenPart x hx, evenPart y hy] at h
    exact h
  · exact P.add_assoc (0, 0) (fun f g h => member_of_rule checks.addAssoc ⟨(0, 0), f, g, h⟩)
  · exact P.add_comm (0, 0) (fun f g => member_of_rule checks.addComm ⟨(0, 0), f, g⟩)
  · exact P.add_zero (0, 0) (fun f => member_of_rule checks.addZero ⟨(0, 0), f⟩)
  · exact P.add_neg (0, 0) (fun f => member_of_rule checks.addNeg ⟨(0, 0), f⟩)
  · intro k
    exact P.scale_add k (0, 0) (fun f g => member_of_rule checks.scaleAdd (k, ⟨(0, 0), f, g⟩))
  · intro k l
    exact P.add_scale k l (0, 0) (fun f => member_of_rule checks.addScale (k, l, ⟨(0, 0), f⟩))
  · intro k l
    exact P.mul_scale k l (0, 0) (fun f => member_of_rule checks.mulScale (k, l, ⟨(0, 0), f⟩))
  · exact P.one_scale (0, 0) (fun f => member_of_rule checks.oneScale ⟨(0, 0), f⟩)

set_option maxHeartbeats 2000000 in
-- Use the same singleton constructors and descent, validity, and
-- representative certificates as RightTokenClosure. For this lemma
-- the additional families are the vector space and bilinearity laws.
private theorem laws_from_certificates :
∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A],
  let Boundary := Nat × Nat
  let GeneratingArrow := Nat ⊕ Fin 4 ⊕ A
  let LinearOperation := Boundary ⊕ (Boundary × K) ⊕ Boundary ⊕ Boundary
  let GluingOperation := (Nat × Nat × Nat) ⊕ (Boundary × Boundary)
  let Operation := GeneratingArrow ⊕ LinearOperation ⊕ GluingOperation
  let shape : Operation → Boundary × List Boundary := fun
    | .inl (.inl n) => ((n, n), [])
    | .inl (.inr (.inl i)) =>
      (if i = 0 then (0, 2) else if i = 1 then (2, 0) else if i = 2 then (2, 2) else (1, 1), [])
    | .inl (.inr (.inr _)) => ((1, 1), [])
    | .inr (.inl (.inl b)) => (b, [])
    | .inr (.inl (.inr (.inl (b, _)))) => (b, [b])
    | .inr (.inl (.inr (.inr (.inl b)))) => (b, [b, b])
    | .inr (.inl (.inr (.inr (.inr b)))) => (b, [b])
    | .inr (.inr (.inl (a, b, c))) => ((a, c), [(a, b), (b, c)])
    | .inr (.inr (.inr ((a, b), (c, d)))) => ((a + c, b + d), [(a, b), (c, d)])
  let Inputs (o : Operation) := Fin (List.length (shape o).2)
  let SortOf (o : Operation) (i : Inputs o) : Boundary := List.get (shape o).2 i
  let Tree := WType Inputs
  let inspect : Tree → Boundary × Prop := WType.elim (Boundary × Prop)
    (fun node => ((shape node.1).1, ∀ i, (node.2 i).1 = SortOf node.1 i ∧ (node.2 i).2))
  let Raw (b : Boundary) := {t : Tree // (inspect t).1 = b ∧ (inspect t).2}
  let make : ∀ o : Operation, (∀ i : Inputs o, Raw (SortOf o i)) → Raw (shape o).1 :=
    fun o xs => ⟨WType.mk o (fun i => (xs i).1), ⟨rfl, fun i => (xs i).2⟩⟩
  let Operations (H : Boundary → Type _) :=
    ∀ o : Operation, (∀ i : Inputs o, H (SortOf o i)) → H (shape o).1
  let identity {H : Boundary → Type _} (op : Operations H) (n : Nat) : H (n, n) :=
    op (.inl (.inl n)) (fun j => Fin.elim0 j)
  let cup {H : Boundary → Type _} (op : Operations H) : H (0, 2) :=
    op (.inl (.inr (.inl 0))) (fun j => Fin.elim0 j)
  let cap {H : Boundary → Type _} (op : Operations H) : H (2, 0) :=
    op (.inl (.inr (.inl 1))) (fun j => Fin.elim0 j)
  let cross {H : Boundary → Type _} (op : Operations H) : H (2, 2) :=
    op (.inl (.inr (.inl 2))) (fun j => Fin.elim0 j)
  let dot {H : Boundary → Type _} (op : Operations H) : H (1, 1) :=
    op (.inl (.inr (.inl 3))) (fun j => Fin.elim0 j)
  let token {H : Boundary → Type _} (op : Operations H) (a : A) : H (1, 1) :=
    op (.inl (.inr (.inr a))) (fun j => Fin.elim0 j)
  let zero {H : Boundary → Type _} (op : Operations H) (b : Boundary) : H b :=
    op (.inr (.inl (.inl b))) (fun j => Fin.elim0 j)
  let scale {H : Boundary → Type _} (op : Operations H) {b : Boundary} (k : K) (f : H b) : H b :=
    op (.inr (.inl (.inr (.inl (b, k))))) (Fin.cases f (fun j => Fin.elim0 j))
  let add {H : Boundary → Type _} (op : Operations H) {b : Boundary} (f g : H b) : H b :=
    op (.inr (.inl (.inr (.inr (.inl b))))) (Fin.cases f (Fin.cases g (fun j => Fin.elim0 j)))
  let odd {H : Boundary → Type _} (op : Operations H) {b : Boundary} (f : H b) : H b :=
    op (.inr (.inl (.inr (.inr (.inr b))))) (Fin.cases f (fun j => Fin.elim0 j))
  let stack {H : Boundary → Type _} (op : Operations H) {a b c : Nat}
      (lower : H (a, b)) (upper : H (b, c)) : H (a, c) :=
    op (.inr (.inr (.inl (a, b, c)))) (Fin.cases lower (Fin.cases upper (fun j => Fin.elim0 j)))
  let tensor {H : Boundary → Type _} (op : Operations H) {a b c d : Nat}
      (left : H (a, b)) (right : H (c, d)) : H (a + c, b + d) :=
    op (.inr (.inr (.inr ((a, b), (c, d))))) (Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)))
  let raw : DiagramOperations K A Raw :=
    { identity := @identity Raw make
      cup := @cup Raw make
      cap := @cap Raw make
      cross := @cross Raw make
      dot := @dot Raw make
      token := @token Raw make
      zero := @zero Raw make
      scale := @scale Raw make
      add := @add Raw make
      odd := @odd Raw make
      stack := @stack Raw make
      tensor := @tensor Raw make }
  let Equation (H : Boundary → Type _) := Σ b : Boundary, H b × H b
  ∀ {Hom : Boundary → Type _} (op : Operations Hom)
    {diagram : ∀ {b}, Raw b → Hom b} {rules : List (Set (Equation Raw))},
    (∀ (o : Operation) (x : ∀ i : Inputs o, Raw (SortOf o i)),
      op o (fun i => diagram (x i)) = diagram (make o x)) →
    (∀ e ∈ {e | ∃ family ∈ rules, e ∈ family}, diagram e.2.1 = diagram e.2.2) →
    (∀ (b : Boundary) (f : Hom b), ∃ t : Raw b, diagram t = f) →
    RuleFamilies raw rules →
  let hom : DiagramOperations K A Hom :=
    { identity := @identity Hom op
      cup := @cup Hom op
      cap := @cap Hom op
      cross := @cross Hom op
      dot := @dot Hom op
      token := @token Hom op
      zero := @zero Hom op
      scale := @scale Hom op
      add := @add Hom op
      odd := @odd Hom op
      stack := @stack Hom op
      tensor := @tensor Hom op }
  DiagramLaws hom := by
  intro K A _ _ _
  intro Boundary GeneratingArrow LinearOperation GluingOperation Operation shape Inputs SortOf
  intro Tree inspect Raw make Operations identity cup cap cross dot token zero scale add odd
  intro stack tensor raw Equation Hom op diagram rules descent valid surj
  intro checks hom
  have P : RuleProjection raw hom diagram {e | ∃ family ∈ rules, e ∈ family} := by
    refine ⟨surj, fun b f g h => valid ⟨b, f, g⟩ h, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      refine (descent (.inl (.inl n)) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inl n))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 0))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 0)))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 1))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 1)))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 2))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 2)))) (funext (fun i => Fin.elim0 i))
    · refine (descent (.inl (.inr (.inl 3))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inl 3)))) (funext (fun i => Fin.elim0 i))
    · intro a
      refine (descent (.inl (.inr (.inr a))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inl (.inr (.inr a)))) (funext (fun i => Fin.elim0 i))
    · intro b
      refine (descent (.inr (.inl (.inl b))) (fun i => Fin.elim0 i)).symm.trans ?_
      exact congrArg (op (.inr (.inl (.inl b)))) (funext (fun i => Fin.elim0 i))
    · intro b k f
      let code : Operation := .inr (.inl (.inr (.inl (b, k))))
      refine (descent code (Fin.cases f (fun i => Fin.elim0 i))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (fun i => Fin.elim0 i)))
    · intro b f g
      let code : Operation := .inr (.inl (.inr (.inr (.inl b))))
      refine (descent code (Fin.cases f (Fin.cases g (fun i => Fin.elim0 i)))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
    · intro b f
      let code : Operation := .inr (.inl (.inr (.inr (.inr b))))
      refine (descent code (Fin.cases f (fun i => Fin.elim0 i))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (fun i => Fin.elim0 i)))
    · intro a b c f g
      let code : Operation := .inr (.inr (.inl (a, b, c)))
      refine (descent code (Fin.cases f (Fin.cases g (fun i => Fin.elim0 i)))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
    · intro a b c d f g
      let code : Operation := .inr (.inr (.inr ((a, b), (c, d))))
      refine (descent code (Fin.cases f (Fin.cases g (fun i => Fin.elim0 i)))).symm.trans ?_
      exact congrArg (op code) (funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
  exact laws_of_families P checks

end CyclicTokenClosure

namespace CyclicTokenClosure

open AffineFrobeniusBrauerPresentation

private noncomputable def nativeOperations (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) :
    let apply := (_root_.AffineFrobeniusBrauerPresentation K A F).1
    let zeroAt (b : Nat × Nat) := apply (.inr (.inl (.inl b))) (fun j => Fin.elim0 j)
    let Hom : Nat × Nat → Type _ := fun b => type_of% (zeroAt b)
    DiagramOperations K A Hom := by
  intro apply zeroAt Hom
  let identity (n : Nat) : Hom (n, n) :=
    apply (.inl (.inl n)) (fun j => Fin.elim0 j)
  let cup : Hom (0, 2) :=
    apply (.inl (.inr (.inl 0))) (fun j => Fin.elim0 j)
  let cap : Hom (2, 0) :=
    apply (.inl (.inr (.inl 1))) (fun j => Fin.elim0 j)
  let cross : Hom (2, 2) :=
    apply (.inl (.inr (.inl 2))) (fun j => Fin.elim0 j)
  let dot : Hom (1, 1) :=
    apply (.inl (.inr (.inl 3))) (fun j => Fin.elim0 j)
  let token (a : A) : Hom (1, 1) :=
    apply (.inl (.inr (.inr a))) (fun j => Fin.elim0 j)
  let addAt {b : Nat × Nat} (f g : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inr (.inl b)))))
      (Fin.cases f (Fin.cases g (fun j => Fin.elim0 j)))
  let scaleAt {b : Nat × Nat} (k : K) (f : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inl (b, k))))) (Fin.cases f (fun j => Fin.elim0 j))
  let odd {b : Nat × Nat} (f : Hom b) : Hom b :=
    apply (.inr (.inl (.inr (.inr (.inr b))))) (Fin.cases f (fun j => Fin.elim0 j))
  let stack {a b c : Nat} (lower : Hom (a, b)) (upper : Hom (b, c)) : Hom (a, c) :=
    apply (.inr (.inr (.inl (a, b, c))))
      (Fin.cases lower (Fin.cases upper (fun j => Fin.elim0 j)))
  let tensor {a b c d : Nat} (left : Hom (a, b)) (right : Hom (c, d)) : Hom (a + c, b + d) :=
    apply (.inr (.inr (.inr ((a, b), (c, d)))))
      (Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)))
  exact
    { identity := identity
      cup := cup
      cap := cap
      cross := cross
      dot := dot
      token := token
      zero := zeroAt
      scale := @scaleAt
      add := @addAt
      odd := @odd
      stack := @stack
      tensor := @tensor }


set_option maxHeartbeats 4000000 in
private theorem nativeLaws (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) :
    DiagramLaws (nativeOperations K A F) := by
  let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
  let apply := presentation.1
  let zeroAt (b : Nat × Nat) := apply (.inr (.inl (.inl b))) (fun j => Fin.elim0 j)
  let Hom : Nat × Nat → Type _ := fun b => type_of% (zeroAt b)
  exact laws_from_certificates K A
    (Hom := Hom) (diagram := fun {_} t => Quotient.mk _ t) apply
    presentation.2.down.1 presentation.2.down.2.1 presentation.2.down.2.2.2.1
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩

end CyclicTokenClosure

namespace CyclicTokenClosure

open AffineFrobeniusBrauerPresentation

private theorem of_closure_certificate {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {H : (Nat × Nat) → Type*} (op : DiagramOperations K A H) (laws : DiagramLaws op)
    (star : A → A) (starStar : Function.Involutive star) (β : Nat → A → H (0, 0)) :
    let close (n : Nat) (a : A) : H (0, 0) :=
      op.stack (op.stack op.cup (op.tensor (op.identity 1) (op.stack (op.token a) (dotPower op n)))) op.cap
    ((∀ n a, β n a = close n a) ∧
      (∀ (k l : K) (a b : A),
        op.token (k • a + l • b) = op.add (op.scale k (op.token a)) (op.scale l (op.token b))) ∧
      op.token 1 = op.identity 1 ∧
      (∀ a b, op.stack (op.token b) (op.token a) = op.token (a * b)) ∧
      (∀ a, op.stack (op.tensor (op.token a) (op.identity 1)) op.cap =
        op.stack (op.tensor (op.identity 1) (op.token (star a))) op.cap) ∧
      (∀ a, op.stack op.cup (op.tensor (op.token a) (op.identity 1)) =
        op.stack op.cup (op.tensor (op.identity 1) (op.token (star a)))) ∧
      (∀ a, op.stack (op.token a) op.dot = op.stack op.dot (op.token a)) ∧
      (∀ n, op.odd (op.identity n) = op.zero (n, n)) ∧
      op.odd op.cup = op.zero (0, 2) ∧ op.odd op.cap = op.zero (2, 0) ∧
      op.odd op.dot = op.zero (1, 1) ∧
      (∀ a, op.odd (op.token a) = op.zero (1, 1)) ∧
      (∀ n, op.odd (dotPower op n) = op.zero (1, 1)) ∧
      (∀ n a, op.odd (β n a) = op.zero (0, 0)) ∧
      (∀ (a b c d e f : Nat) (x : H (a, b)) (y : H (b, c)) (u : H (d, e)) (v : H (e, f)),
        op.odd x = op.zero (a, b) → op.odd y = op.zero (b, c) →
        op.odd u = op.zero (d, e) → op.odd v = op.zero (e, f) →
        op.stack (op.tensor x u) (op.tensor y v) = op.tensor (op.stack x y) (op.stack u v))) →
    ∀ n : Nat,
      (∀ (k l : K) (a b : A), β n (k • a + l • b) = op.add (op.scale k (β n a)) (op.scale l (β n b))) ∧
      (∀ a b : A, β n (a * b) = β n (b * a)) ∧
      (∀ c : A, c ∈ Submodule.span K {c : A | ∃ a b : A, c = a * b - b * a} → β n c = op.zero (0, 0)) := by
  intro close certificate
  obtain ⟨formula, linearToken, _, mulToken, capSlide, cupSlide, commuteDot, evenId,
    _, _, _, evenToken, evenPower, _, interchange⟩ := certificate
  exact of_relations op laws star starStar β formula linearToken mulToken capSlide cupSlide
    commuteDot (evenId 1) evenToken evenPower (interchange 1 1 1 1 1 1)

end CyclicTokenClosure

set_option diagnostics true in
theorem CyclicTokenClosure : (
∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A]
  (F : _root_.SymmetricInvolutiveFrobeniusData K A)
  (purelyEven : F.1 1 = ⊥),
  let β := (_root_.RightTokenClosure K A F purelyEven).1
  let apply := (_root_.AffineFrobeniusBrauerPresentation K A F).1
  let zero := apply (.inr (.inl (.inl (0, 0)))) (fun j => Fin.elim0 j)
  let EndUnit := type_of% zero
  let add (f g : EndUnit) : EndUnit :=
    apply (.inr (.inl (.inr (.inr (.inl (0, 0))))))
      (Fin.cases f (Fin.cases g (fun j => Fin.elim0 j)))
  let scale (k : K) (f : EndUnit) : EndUnit :=
    apply (.inr (.inl (.inr (.inl ((0, 0), k)))))
      (Fin.cases f (fun j => Fin.elim0 j))
  let commutators := Submodule.span K {c : A | ∃ a b : A, c = a * b - b * a}
  ∀ n : Nat,
    (∀ (k l : K) (a b : A), β n (k • a + l • b) = add (scale k (β n a)) (scale l (β n b))) ∧
    (∀ a b : A, β n (a * b) = β n (b * a)) ∧
    (∀ c : A, c ∈ commutators → β n c = zero)
) :=
(by
  intro K A _ _ _ F purelyEven β apply zero EndUnit add scale commutators
  let op := CyclicTokenClosure.nativeOperations K A F
  have laws := CyclicTokenClosure.nativeLaws K A F
  have starStar : Function.Involutive (fun a : A => F.2.2.1 a) := by
    obtain ⟨_, _, _, _, _, _, _, _, involutive, _, _⟩ := F.2.2.2
    exact involutive
  exact CyclicTokenClosure.of_closure_certificate op laws (fun a => F.2.2.1 a) starStar β
    (_root_.RightTokenClosure K A F purelyEven).2)

#print axioms CyclicTokenClosure
