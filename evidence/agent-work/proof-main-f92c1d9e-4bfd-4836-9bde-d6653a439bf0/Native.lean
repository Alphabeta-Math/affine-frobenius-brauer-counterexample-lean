import Mathlib.Data.W.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Dedup
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Module.MinimalAxioms
import BrauerCounterexample.SymmetricInvolutiveFrobeniusData

set_option maxHeartbeats 2000000

/-
The manuscript's §1 incorporates arXiv:2403.09103v2, Definitions 3.1 and 3.7.
Its diagram operations are encoded by boundary-checked W-trees. The quotient
uses the intersection of all indexed setoids closed under the constructors
and containing the source equations. Thus even equations used inside other
diagrams hold, and equality is governed by the least such family. The chosen
homogeneous basis and its trace-left-dual give the ordinary and left-leg bent
teleporter expansions of §3.2. The odd projection supplies both homogeneous
parts for imposing superinterchange on all diagrams.

The retained Prerequisite checkpoint gives the same reviewed construction.
The native module uses the registered Frobenius-data declaration instead of
the checkpoint's duplicate declaration. The support below lifts individual
raw rule families using the descent, defining-equation and representative
certificates of the reviewed value. Its symbolic carriers let downstream
proofs keep the large quotient type behind the presentation projection.

The literature defect is arXiv:2403.09103v2, Definition 4.3 (p. 20) and
Conjecture 4.4 (p. 21). Over C[S3], the full positive involution eigenbasis
can include (12) − (23). This commutator has zero internal token closure.
A permitted bubble with that label gives a zero decorated through-string;
see the manuscript's cyclicity lemma and counterexample, and
docs/literature-errors.md for the two-dot case. This presentation retains
the source defining equations and leaves any corrected basis claim open.
-/

namespace AffineFrobeniusBrauerPresentation

/-- The operations used to describe a relation at its indexed boundary. -/
structure DiagramOperations (K A : Type*) (H : Nat × Nat → Type*) where
  identity (n : Nat) : H (n, n)
  cup : H (0, 2)
  cap : H (2, 0)
  cross : H (2, 2)
  dot : H (1, 1)
  token : A → H (1, 1)
  zero (b : Nat × Nat) : H b
  scale {b : Nat × Nat} : K → H b → H b
  add {b : Nat × Nat} : H b → H b → H b
  odd {b : Nat × Nat} : H b → H b
  stack {a b c : Nat} : H (a, b) → H (b, c) → H (a, c)
  tensor {a b c d : Nat} : H (a, b) → H (c, d) → H (a + c, b + d)

variable {K A : Type*} {Raw Hom : Nat × Nat → Type*}
variable {raw : DiagramOperations K A Raw} {hom : DiagramOperations K A Hom}
variable {diagram : ∀ {b}, Raw b → Hom b}
variable {relations : Set (Σ b : Nat × Nat, Raw b × Raw b)}

def shift {H : Nat × Nat → Type*} {a b c d : Nat} (h : a = c) (k : b = d)
    (f : H (a, b)) : H (c, d) :=
  Eq.mp (congrArg (fun n => H (n, d)) h) (Eq.mp (congrArg (fun n => H (a, n)) k) f)

def DiagramOperations.part [One K] [Neg K] {H : Nat × Nat → Type*}
    (op : DiagramOperations K A H) {b : Nat × Nat} (p : Bool) (f : H b) : H b :=
  if p then op.odd f else op.add f (op.scale (-1) (op.odd f))

/-- The certificates used to pass individual raw relation families to Hom. -/
structure RuleProjection (raw : DiagramOperations K A Raw) (hom : DiagramOperations K A Hom)
    (diagram : ∀ {b}, Raw b → Hom b)
    (relations : Set (Σ b : Nat × Nat, Raw b × Raw b)) : Prop where
  surj (b : Nat × Nat) (f : Hom b) : ∃ t : Raw b, diagram t = f
  valid (b : Nat × Nat) (f g : Raw b) : ⟨b, f, g⟩ ∈ relations → diagram f = diagram g
  map_identity (n : Nat) : diagram (raw.identity n) = hom.identity n
  map_cup : diagram raw.cup = hom.cup
  map_cap : diagram raw.cap = hom.cap
  map_cross : diagram raw.cross = hom.cross
  map_dot : diagram raw.dot = hom.dot
  map_token (a : A) : diagram (raw.token a) = hom.token a
  map_zero (b : Nat × Nat) : diagram (raw.zero b) = hom.zero b
  map_scale {b : Nat × Nat} (k : K) (f : Raw b) :
    diagram (raw.scale k f) = hom.scale k (diagram f)
  map_add {b : Nat × Nat} (f g : Raw b) :
    diagram (raw.add f g) = hom.add (diagram f) (diagram g)
  map_odd {b : Nat × Nat} (f : Raw b) : diagram (raw.odd f) = hom.odd (diagram f)
  map_stack {a b c : Nat} (f : Raw (a, b)) (g : Raw (b, c)) :
    diagram (raw.stack f g) = hom.stack (diagram f) (diagram g)
  map_tensor {a b c d : Nat} (f : Raw (a, b)) (g : Raw (c, d)) :
    diagram (raw.tensor f g) = hom.tensor (diagram f) (diagram g)

namespace RuleProjection

variable (P : RuleProjection raw hom diagram relations)

theorem map_shift {a b c d : Nat} (h : a = c) (k : b = d) (f : Raw (a, b)) :
    diagram (shift h k f) = shift h k (diagram f) := by
  cases h
  cases k
  rfl

include P in
theorem map_part [One K] [Neg K] {b : Nat × Nat} (p : Bool) (f : Raw b) :
    diagram (raw.part p f) = hom.part p (diagram f) := by
  cases p <;> simp [DiagramOperations.part, P.map_odd, P.map_add, P.map_scale]

include P in
theorem map_sum {b : Nat × Nat} (xs : List (Raw b)) :
    diagram (xs.foldr raw.add (raw.zero b)) =
      (xs.map (fun f => diagram f)).foldr hom.add (hom.zero b) := by
  induction xs with
  | nil => exact P.map_zero b
  | cons f xs ih => simp only [List.foldr_cons, List.map_cons, P.map_add, ih]

/-- The relation inventory uses a list of families. A fixed index and an
explicit argument give a raw equation without searching the full list. -/
theorem mem_rule {B Arg : Type*} {T : B → Type*}
    (rules : List (Set (Σ b : B, T b × T b)))
    (i : Nat) (hi : i < rules.length) (family : Arg → (Σ b : B, T b × T b))
    (atIndex : rules[i] = Set.range family) (arg : Arg) :
    family arg ∈ {e | ∃ s ∈ rules, e ∈ s} :=
  by
    refine ⟨rules[i], List.getElem_mem hi, ?_⟩
    rw [atIndex]
    exact ⟨arg, rfl⟩

end RuleProjection

/-- Additive structure with the presented zero and addition, using scalar
multiplication by `-1` for negation. The laws are the corresponding quotient
relations at one boundary. -/
abbrev DiagramOperations.addCommGroup [One K] [Neg K] (b : Nat × Nat)
    (op : DiagramOperations K A Hom)
    (assoc : ∀ x y z : Hom b, op.add (op.add x y) z = op.add x (op.add y z))
    (comm : ∀ x y : Hom b, op.add x y = op.add y x)
    (rightZero : ∀ x : Hom b, op.add x (op.zero b) = x)
    (rightNeg : ∀ x : Hom b, op.add x (op.scale (-1) x) = op.zero b) :
    AddCommGroup (Hom b) := by
  letI : Zero (Hom b) := ⟨op.zero b⟩
  letI : Add (Hom b) := ⟨op.add⟩
  letI : Neg (Hom b) := ⟨op.scale (-1)⟩
  exact { AddGroup.ofRightAxioms assoc rightZero rightNeg with add_comm := comm }

/-- The scalar action of the module is the presented scalar operation. -/
abbrev DiagramOperations.module [Field K] (b : Nat × Nat)
    (op : DiagramOperations K A Hom)
    (assoc : ∀ x y z : Hom b, op.add (op.add x y) z = op.add x (op.add y z))
    (comm : ∀ x y : Hom b, op.add x y = op.add y x)
    (rightZero : ∀ x : Hom b, op.add x (op.zero b) = x)
    (rightNeg : ∀ x : Hom b, op.add x (op.scale (-1) x) = op.zero b)
    (scaleAdd : ∀ k (x y : Hom b), op.scale k (op.add x y) = op.add (op.scale k x) (op.scale k y))
    (addScale : ∀ k l (x : Hom b), op.scale (k + l) x = op.add (op.scale k x) (op.scale l x))
    (mulScale : ∀ k l (x : Hom b), op.scale (k * l) x = op.scale k (op.scale l x))
    (oneScale : ∀ x : Hom b, op.scale 1 x = x) :
    letI := op.addCommGroup b assoc comm rightZero rightNeg
    Module K (Hom b) := by
  letI := op.addCommGroup b assoc comm rightZero rightNeg
  letI : SMul K (Hom b) := ⟨op.scale⟩
  exact Module.ofMinimalAxioms scaleAdd addScale mulScale oneScale

def DiagramOperations.ordinaryTeleporter {H : Nat × Nat → Type*} {ι : Type*}
    (op : DiagramOperations K A H) (basis dual : ι → A) (indices : List ι) : H (2, 2) :=
  (indices.map fun i => op.tensor (op.token (basis i)) (op.token (dual i))).foldr
    op.add (op.zero (2, 2))

def DiagramOperations.bentTeleporter {H : Nat × Nat → Type*} {ι : Type*}
    (op : DiagramOperations K A H) (basis dual : ι → A) (indices : List ι)
    (star : A → A) : H (2, 2) :=
  (indices.map fun i =>
    op.stack (op.stack (op.tensor (op.token (dual i)) (op.identity 1)) op.cap)
      (op.stack op.cup (op.tensor (op.token (star (basis i))) (op.identity 1)))).foldr
    op.add (op.zero (2, 2))

namespace RuleProjection

variable (P : RuleProjection raw hom diagram relations)
include P


theorem add_assoc (b : Nat × Nat)
    (member : ∀ (f g h : Raw b),
      ⟨_, (raw.add (raw.add f g) h),
      (raw.add f (raw.add g h))⟩ ∈ relations) (f g h : Hom b) :
    (hom.add (hom.add f g) h) =
      (hom.add f (hom.add g h)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  obtain ⟨h, rfl⟩ := P.surj _ h
  simpa only [P.map_add] using P.valid _ _ _ (member f g h)

theorem add_comm (b : Nat × Nat)
    (member : ∀ (f g : Raw b),
      ⟨_, (raw.add f g),
      (raw.add g f)⟩ ∈ relations) (f g : Hom b) :
    (hom.add f g) =
      (hom.add g f) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_add] using P.valid _ _ _ (member f g)

theorem add_zero (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.add f (raw.zero b)),
      f⟩ ∈ relations) (f : Hom b) :
    (hom.add f (hom.zero b)) =
      f := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_add, P.map_zero] using P.valid _ _ _ (member f)

theorem add_neg [Field K] (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.add f (raw.scale (-1) f)),
      (raw.zero b)⟩ ∈ relations) (f : Hom b) :
    (hom.add f (hom.scale (-1) f)) =
      (hom.zero b) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_add, P.map_scale, P.map_zero] using P.valid _ _ _ (member f)

theorem one_scale [Field K] (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.scale 1 f),
      f⟩ ∈ relations) (f : Hom b) :
    (hom.scale 1 f) =
      f := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_scale] using P.valid _ _ _ (member f)

theorem zero_scale [Field K] (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.scale 0 f),
      (raw.zero b)⟩ ∈ relations) (f : Hom b) :
    (hom.scale 0 f) =
      (hom.zero b) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_scale, P.map_zero] using P.valid _ _ _ (member f)

theorem scale_zero (k : K) (b : Nat × Nat)
    (member : ⟨b, (raw.scale k (raw.zero b)),
      (raw.zero b)⟩ ∈ relations) :
    (hom.scale k (hom.zero b)) =
      (hom.zero b) := by
  simpa only [P.map_scale, P.map_zero] using P.valid b _ _ member

theorem mul_scale [Field K] (k l : K) (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.scale (k * l) f),
      (raw.scale k (raw.scale l f))⟩ ∈ relations) (f : Hom b) :
    (hom.scale (k * l) f) =
      (hom.scale k (hom.scale l f)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_scale] using P.valid _ _ _ (member f)

theorem add_scale [Field K] (k l : K) (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.scale (k + l) f),
      (raw.add (raw.scale k f) (raw.scale l f))⟩ ∈ relations) (f : Hom b) :
    (hom.scale (k + l) f) =
      (hom.add (hom.scale k f) (hom.scale l f)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_scale, P.map_add] using P.valid _ _ _ (member f)

theorem scale_add (k : K) (b : Nat × Nat)
    (member : ∀ (f g : Raw b),
      ⟨_, (raw.scale k (raw.add f g)),
      (raw.add (raw.scale k f) (raw.scale k g))⟩ ∈ relations) (f g : Hom b) :
    (hom.scale k (hom.add f g)) =
      (hom.add (hom.scale k f) (hom.scale k g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_scale, P.map_add] using P.valid _ _ _ (member f g)

theorem odd_zero (b : Nat × Nat)
    (member : ⟨_, (raw.odd (raw.zero b)),
      (raw.zero b)⟩ ∈ relations) :
    (hom.odd (hom.zero b)) =
      (hom.zero b) := by
  simpa only [P.map_odd, P.map_zero] using P.valid _ _ _ member

theorem odd_add (b : Nat × Nat)
    (member : ∀ (f g : Raw b),
      ⟨_, (raw.odd (raw.add f g)),
      (raw.add (raw.odd f) (raw.odd g))⟩ ∈ relations) (f g : Hom b) :
    (hom.odd (hom.add f g)) =
      (hom.add (hom.odd f) (hom.odd g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_odd, P.map_add] using P.valid _ _ _ (member f g)

theorem odd_scale (k : K) (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.odd (raw.scale k f)),
      (raw.scale k (raw.odd f))⟩ ∈ relations) (f : Hom b) :
    (hom.odd (hom.scale k f)) =
      (hom.scale k (hom.odd f)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_odd, P.map_scale] using P.valid _ _ _ (member f)

theorem odd_odd (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.odd (raw.odd f)),
      (raw.odd f)⟩ ∈ relations) (f : Hom b) :
    (hom.odd (hom.odd f)) =
      (hom.odd f) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_odd] using P.valid _ _ _ (member f)

theorem identity_stack (a b : Nat)
    (member : ∀ (f : Raw (a, b)),
      ⟨_, (raw.stack (raw.identity a) f),
      f⟩ ∈ relations) (f : Hom (a, b)) :
    (hom.stack (hom.identity a) f) =
      f := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_stack, P.map_identity] using P.valid _ _ _ (member f)

theorem stack_identity (a b : Nat)
    (member : ∀ (f : Raw (a, b)),
      ⟨_, (raw.stack f (raw.identity b)),
      f⟩ ∈ relations) (f : Hom (a, b)) :
    (hom.stack f (hom.identity b)) =
      f := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_stack, P.map_identity] using P.valid _ _ _ (member f)

theorem stack_assoc (a b c d : Nat)
    (member : ∀ (f : Raw (a, b)) (g : Raw (b, c)) (h : Raw (c, d)),
      ⟨_, (raw.stack (raw.stack f g) h),
      (raw.stack f (raw.stack g h))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (b, c)) (h : Hom (c, d)) :
    (hom.stack (hom.stack f g) h) =
      (hom.stack f (hom.stack g h)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  obtain ⟨h, rfl⟩ := P.surj _ h
  simpa only [P.map_stack] using P.valid _ _ _ (member f g h)

theorem tensor_identity_identity (a b : Nat)
    (member : ⟨_, (raw.tensor (raw.identity a) (raw.identity b)),
      (raw.identity (a + b))⟩ ∈ relations) :
    (hom.tensor (hom.identity a) (hom.identity b)) =
      (hom.identity (a + b)) := by
  simpa only [P.map_tensor, P.map_identity] using P.valid _ _ _ member

theorem identity_tensor (a b : Nat)
    (member : ∀ (f : Raw (a, b)),
      ⟨_, (shift (Nat.zero_add a) (Nat.zero_add b) (raw.tensor (raw.identity 0) f)),
      f⟩ ∈ relations) (f : Hom (a, b)) :
    (shift (Nat.zero_add a) (Nat.zero_add b) (hom.tensor (hom.identity 0) f)) =
      f := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_tensor, P.map_identity, map_shift] using P.valid _ _ _ (member f)

theorem tensor_identity (a b : Nat)
    (member : ∀ (f : Raw (a, b)),
      ⟨_, (raw.tensor f (raw.identity 0)),
      f⟩ ∈ relations) (f : Hom (a, b)) :
    (hom.tensor f (hom.identity 0)) =
      f := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_tensor, P.map_identity] using P.valid _ _ _ (member f)

theorem tensor_assoc (a b c d e f : Nat)
    (member : ∀ (x : Raw (a, b)) (y : Raw (c, d)) (z : Raw (e, f)),
      ⟨_, (shift (Nat.add_assoc a c e) (Nat.add_assoc b d f) (raw.tensor (raw.tensor x y) z)),
      (raw.tensor x (raw.tensor y z))⟩ ∈ relations) (x : Hom (a, b)) (y : Hom (c, d)) (z : Hom (e, f)) :
    (shift (Nat.add_assoc a c e) (Nat.add_assoc b d f) (hom.tensor (hom.tensor x y) z)) =
      (hom.tensor x (hom.tensor y z)) := by
  obtain ⟨x, rfl⟩ := P.surj _ x
  obtain ⟨y, rfl⟩ := P.surj _ y
  obtain ⟨z, rfl⟩ := P.surj _ z
  simpa only [P.map_tensor, map_shift] using P.valid _ _ _ (member x y z)

theorem zero_stack (a b c : Nat)
    (member : ∀ (g : Raw (b, c)),
      ⟨(a, c), (raw.stack (raw.zero (a, b)) g),
      (raw.zero (a, c))⟩ ∈ relations) (g : Hom (b, c)) :
    (hom.stack (hom.zero (a, b)) g) =
      (hom.zero (a, c)) := by
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_stack, P.map_zero] using P.valid (a, c) _ _ (member g)

theorem stack_zero (a b c : Nat)
    (member : ∀ (f : Raw (a, b)),
      ⟨(a, c), (raw.stack f (raw.zero (b, c))),
      (raw.zero (a, c))⟩ ∈ relations) (f : Hom (a, b)) :
    (hom.stack f (hom.zero (b, c))) =
      (hom.zero (a, c)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_stack, P.map_zero] using P.valid (a, c) _ _ (member f)

theorem add_stack (a b c : Nat)
    (member : ∀ (f f' : Raw (a, b)) (g : Raw (b, c)),
      ⟨_, (raw.stack (raw.add f f') g),
      (raw.add (raw.stack f g) (raw.stack f' g))⟩ ∈ relations) (f f' : Hom (a, b)) (g : Hom (b, c)) :
    (hom.stack (hom.add f f') g) =
      (hom.add (hom.stack f g) (hom.stack f' g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨f', rfl⟩ := P.surj _ f'
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_stack, P.map_add] using P.valid _ _ _ (member f f' g)

theorem stack_add (a b c : Nat)
    (member : ∀ (f : Raw (a, b)) (g g' : Raw (b, c)),
      ⟨_, (raw.stack f (raw.add g g')),
      (raw.add (raw.stack f g) (raw.stack f g'))⟩ ∈ relations) (f : Hom (a, b)) (g g' : Hom (b, c)) :
    (hom.stack f (hom.add g g')) =
      (hom.add (hom.stack f g) (hom.stack f g')) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  obtain ⟨g', rfl⟩ := P.surj _ g'
  simpa only [P.map_stack, P.map_add] using P.valid _ _ _ (member f g g')

theorem scale_stack (a b c : Nat) (k : K)
    (member : ∀ (f : Raw (a, b)) (g : Raw (b, c)),
      ⟨_, (raw.stack (raw.scale k f) g),
      (raw.scale k (raw.stack f g))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (b, c)) :
    (hom.stack (hom.scale k f) g) =
      (hom.scale k (hom.stack f g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_stack, P.map_scale] using P.valid _ _ _ (member f g)

theorem stack_scale (a b c : Nat) (k : K)
    (member : ∀ (f : Raw (a, b)) (g : Raw (b, c)),
      ⟨_, (raw.stack f (raw.scale k g)),
      (raw.scale k (raw.stack f g))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (b, c)) :
    (hom.stack f (hom.scale k g)) =
      (hom.scale k (hom.stack f g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_stack, P.map_scale] using P.valid _ _ _ (member f g)

theorem odd_stack_parts [Field K] (a b c : Nat) (p q : Bool)
    (member : ∀ (f : Raw (a, b)) (g : Raw (b, c)),
      ⟨_, (raw.odd (raw.stack (raw.part p f) (raw.part q g))),
      (if Bool.xor p q then (raw.stack (raw.part p f) (raw.part q g)) else (raw.zero (a, c)))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (b, c)) :
    (hom.odd (hom.stack (hom.part p f) (hom.part q g))) =
      (if Bool.xor p q then (hom.stack (hom.part p f) (hom.part q g)) else (hom.zero (a, c))) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_odd, P.map_stack, P.map_part, P.map_zero, apply_ite] using P.valid _ _ _ (member f g)

theorem zero_tensor (a b c d : Nat)
    (member : ∀ (g : Raw (c, d)),
      ⟨(a + c, b + d), (raw.tensor (raw.zero (a, b)) g),
      (raw.zero (a + c, b + d))⟩ ∈ relations) (g : Hom (c, d)) :
    (hom.tensor (hom.zero (a, b)) g) =
      (hom.zero (a + c, b + d)) := by
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_tensor, P.map_zero] using P.valid (a + c, b + d) _ _ (member g)

theorem tensor_zero (a b c d : Nat)
    (member : ∀ (f : Raw (a, b)),
      ⟨(a + c, b + d), (raw.tensor f (raw.zero (c, d))),
      (raw.zero (a + c, b + d))⟩ ∈ relations) (f : Hom (a, b)) :
    (hom.tensor f (hom.zero (c, d))) =
      (hom.zero (a + c, b + d)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_tensor, P.map_zero] using P.valid (a + c, b + d) _ _ (member f)

theorem add_tensor (a b c d : Nat)
    (member : ∀ (f f' : Raw (a, b)) (g : Raw (c, d)),
      ⟨_, (raw.tensor (raw.add f f') g),
      (raw.add (raw.tensor f g) (raw.tensor f' g))⟩ ∈ relations) (f f' : Hom (a, b)) (g : Hom (c, d)) :
    (hom.tensor (hom.add f f') g) =
      (hom.add (hom.tensor f g) (hom.tensor f' g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨f', rfl⟩ := P.surj _ f'
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_tensor, P.map_add] using P.valid _ _ _ (member f f' g)

theorem tensor_add (a b c d : Nat)
    (member : ∀ (f : Raw (a, b)) (g g' : Raw (c, d)),
      ⟨_, (raw.tensor f (raw.add g g')),
      (raw.add (raw.tensor f g) (raw.tensor f g'))⟩ ∈ relations) (f : Hom (a, b)) (g g' : Hom (c, d)) :
    (hom.tensor f (hom.add g g')) =
      (hom.add (hom.tensor f g) (hom.tensor f g')) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  obtain ⟨g', rfl⟩ := P.surj _ g'
  simpa only [P.map_tensor, P.map_add] using P.valid _ _ _ (member f g g')

theorem scale_tensor (a b c d : Nat) (k : K)
    (member : ∀ (f : Raw (a, b)) (g : Raw (c, d)),
      ⟨_, (raw.tensor (raw.scale k f) g),
      (raw.scale k (raw.tensor f g))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (c, d)) :
    (hom.tensor (hom.scale k f) g) =
      (hom.scale k (hom.tensor f g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_tensor, P.map_scale] using P.valid _ _ _ (member f g)

theorem tensor_scale (a b c d : Nat) (k : K)
    (member : ∀ (f : Raw (a, b)) (g : Raw (c, d)),
      ⟨_, (raw.tensor f (raw.scale k g)),
      (raw.scale k (raw.tensor f g))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (c, d)) :
    (hom.tensor f (hom.scale k g)) =
      (hom.scale k (hom.tensor f g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_tensor, P.map_scale] using P.valid _ _ _ (member f g)

theorem odd_tensor_parts [Field K] (a b c d : Nat) (p q : Bool)
    (member : ∀ (f : Raw (a, b)) (g : Raw (c, d)),
      ⟨_, (raw.odd (raw.tensor (raw.part p f) (raw.part q g))),
      (if Bool.xor p q then (raw.tensor (raw.part p f) (raw.part q g)) else (raw.zero (a + c, b + d)))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (c, d)) :
    (hom.odd (hom.tensor (hom.part p f) (hom.part q g))) =
      (if Bool.xor p q then (hom.tensor (hom.part p f) (hom.part q g)) else (hom.zero (a + c, b + d))) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_odd, P.map_tensor, P.map_part, P.map_zero, apply_ite] using P.valid _ _ _ (member f g)

theorem odd_identity (n : Nat)
    (member : ⟨_, (raw.odd (raw.identity n)),
      (raw.zero (n, n))⟩ ∈ relations) :
    (hom.odd (hom.identity n)) =
      (hom.zero (n, n)) := by
  simpa only [P.map_odd, P.map_identity, P.map_zero] using P.valid _ _ _ member

theorem superinterchange [Field K] (a b c d e f : Nat) (p q r s : Bool)
    (member : ∀ (x : Raw (a, b)) (y : Raw (b, c)) (z : Raw (d, e)) (w : Raw (e, f)),
      ⟨_, (raw.stack
        (raw.tensor (raw.part p x) (raw.part r z))
        (raw.tensor (raw.part q y) (raw.part s w))),
      (raw.scale (if p && s then -1 else 1)
        (raw.tensor (raw.stack (raw.part p x) (raw.part q y)) (raw.stack (raw.part r z) (raw.part s w))))⟩ ∈ relations) (x : Hom (a, b)) (y : Hom (b, c)) (z : Hom (d, e)) (w : Hom (e, f)) :
    (hom.stack
        (hom.tensor (hom.part p x) (hom.part r z))
        (hom.tensor (hom.part q y) (hom.part s w))) =
      (hom.scale (if p && s then -1 else 1)
        (hom.tensor (hom.stack (hom.part p x) (hom.part q y)) (hom.stack (hom.part r z) (hom.part s w)))) := by
  obtain ⟨x, rfl⟩ := P.surj _ x
  obtain ⟨y, rfl⟩ := P.surj _ y
  obtain ⟨z, rfl⟩ := P.surj _ z
  obtain ⟨w, rfl⟩ := P.surj _ w
  simpa only [P.map_stack, P.map_tensor, P.map_part, P.map_scale] using P.valid _ _ _ (member x y z w)

theorem odd_cup
    (member : ⟨_, (raw.odd (raw.cup)),
      (raw.zero (0, 2))⟩ ∈ relations) :
    (hom.odd (hom.cup)) =
      (hom.zero (0, 2)) := by
  simpa only [P.map_odd, P.map_cup, P.map_zero] using P.valid _ _ _ member

theorem odd_cap
    (member : ⟨_, (raw.odd (raw.cap)),
      (raw.zero (2, 0))⟩ ∈ relations) :
    (hom.odd (hom.cap)) =
      (hom.zero (2, 0)) := by
  simpa only [P.map_odd, P.map_cap, P.map_zero] using P.valid _ _ _ member

theorem odd_cross
    (member : ⟨_, (raw.odd (raw.cross)),
      (raw.zero (2, 2))⟩ ∈ relations) :
    (hom.odd (hom.cross)) =
      (hom.zero (2, 2)) := by
  simpa only [P.map_odd, P.map_cross, P.map_zero] using P.valid _ _ _ member

theorem odd_dot
    (member : ⟨_, (raw.odd (raw.dot)),
      (raw.zero (1, 1))⟩ ∈ relations) :
    (hom.odd (hom.dot)) =
      (hom.zero (1, 1)) := by
  simpa only [P.map_odd, P.map_dot, P.map_zero] using P.valid _ _ _ member

theorem odd_token (p : ZMod 2) (a : A)
    (member : ⟨_, (raw.odd (raw.token a)),
      (if p = 1 then (raw.token a) else (raw.zero (1, 1)))⟩ ∈ relations) :
    (hom.odd (hom.token a)) =
      (if p = 1 then (hom.token a) else (hom.zero (1, 1))) := by
  simpa only [P.map_odd, P.map_token, P.map_zero, apply_ite] using P.valid _ _ _ member

theorem cross_involutive
    (member : ⟨_, (raw.stack (a := 2) (b := 2) (c := 2) (raw.cross) (raw.cross)),
      (raw.identity 2)⟩ ∈ relations) :
    (hom.stack (a := 2) (b := 2) (c := 2) (hom.cross) (hom.cross)) =
      (hom.identity 2) := by
  simpa only [P.map_stack, P.map_cross, P.map_identity] using P.valid _ _ _ member

theorem cross_braid
    (member : ⟨_, (raw.stack (a := 3) (b := 3) (c := 3) (raw.stack (a := 3) (b := 3) (c := 3)
        (raw.tensor (a := 2) (b := 2) (c := 1) (d := 1) (raw.cross) (raw.identity 1))
        (raw.tensor (a := 1) (b := 1) (c := 2) (d := 2) (raw.identity 1) (raw.cross)))
        (raw.tensor (a := 2) (b := 2) (c := 1) (d := 1) (raw.cross) (raw.identity 1))),
      (raw.stack (a := 3) (b := 3) (c := 3) (raw.stack (a := 3) (b := 3) (c := 3)
        (raw.tensor (a := 1) (b := 1) (c := 2) (d := 2) (raw.identity 1) (raw.cross))
        (raw.tensor (a := 2) (b := 2) (c := 1) (d := 1) (raw.cross) (raw.identity 1)))
        (raw.tensor (a := 1) (b := 1) (c := 2) (d := 2) (raw.identity 1) (raw.cross)))⟩ ∈ relations) :
    (hom.stack (a := 3) (b := 3) (c := 3) (hom.stack (a := 3) (b := 3) (c := 3)
        (hom.tensor (a := 2) (b := 2) (c := 1) (d := 1) (hom.cross) (hom.identity 1))
        (hom.tensor (a := 1) (b := 1) (c := 2) (d := 2) (hom.identity 1) (hom.cross)))
        (hom.tensor (a := 2) (b := 2) (c := 1) (d := 1) (hom.cross) (hom.identity 1))) =
      (hom.stack (a := 3) (b := 3) (c := 3) (hom.stack (a := 3) (b := 3) (c := 3)
        (hom.tensor (a := 1) (b := 1) (c := 2) (d := 2) (hom.identity 1) (hom.cross))
        (hom.tensor (a := 2) (b := 2) (c := 1) (d := 1) (hom.cross) (hom.identity 1)))
        (hom.tensor (a := 1) (b := 1) (c := 2) (d := 2) (hom.identity 1) (hom.cross))) := by
  simpa only [P.map_stack, P.map_tensor, P.map_cross, P.map_identity] using P.valid _ _ _ member

theorem snake_left
    (member : ⟨_, (raw.stack (a := 1) (b := 3) (c := 1)
        (raw.tensor (a := 0) (b := 2) (c := 1) (d := 1) (raw.cup) (raw.identity 1))
        (raw.tensor (a := 1) (b := 1) (c := 2) (d := 0) (raw.identity 1) (raw.cap))),
      (raw.identity 1)⟩ ∈ relations) :
    (hom.stack (a := 1) (b := 3) (c := 1)
        (hom.tensor (a := 0) (b := 2) (c := 1) (d := 1) (hom.cup) (hom.identity 1))
        (hom.tensor (a := 1) (b := 1) (c := 2) (d := 0) (hom.identity 1) (hom.cap))) =
      (hom.identity 1) := by
  simpa only [P.map_stack, P.map_tensor, P.map_cup, P.map_identity, P.map_cap] using P.valid _ _ _ member

theorem snake_right
    (member : ⟨_, (raw.stack (a := 1) (b := 3) (c := 1)
        (raw.tensor (a := 1) (b := 1) (c := 0) (d := 2) (raw.identity 1) (raw.cup))
        (raw.tensor (a := 2) (b := 0) (c := 1) (d := 1) (raw.cap) (raw.identity 1))),
      (raw.identity 1)⟩ ∈ relations) :
    (hom.stack (a := 1) (b := 3) (c := 1)
        (hom.tensor (a := 1) (b := 1) (c := 0) (d := 2) (hom.identity 1) (hom.cup))
        (hom.tensor (a := 2) (b := 0) (c := 1) (d := 1) (hom.cap) (hom.identity 1))) =
      (hom.identity 1) := by
  simpa only [P.map_stack, P.map_tensor, P.map_identity, P.map_cup, P.map_cap] using P.valid _ _ _ member

theorem cross_cap
    (member : ⟨_, (raw.stack (a := 2) (b := 2) (c := 0) (raw.cross) (raw.cap)),
      (raw.cap)⟩ ∈ relations) :
    (hom.stack (a := 2) (b := 2) (c := 0) (hom.cross) (hom.cap)) =
      (hom.cap) := by
  simpa only [P.map_stack, P.map_cross, P.map_cap] using P.valid _ _ _ member

theorem cross_cap_slide
    (member : ⟨_, (raw.stack (a := 3) (b := 3) (c := 1)
        (raw.tensor (a := 2) (b := 2) (c := 1) (d := 1) (raw.cross) (raw.identity 1))
        (raw.tensor (a := 1) (b := 1) (c := 2) (d := 0) (raw.identity 1) (raw.cap))),
      (raw.stack (a := 3) (b := 3) (c := 1)
        (raw.tensor (a := 1) (b := 1) (c := 2) (d := 2) (raw.identity 1) (raw.cross))
        (raw.tensor (a := 2) (b := 0) (c := 1) (d := 1) (raw.cap) (raw.identity 1)))⟩ ∈ relations) :
    (hom.stack (a := 3) (b := 3) (c := 1)
        (hom.tensor (a := 2) (b := 2) (c := 1) (d := 1) (hom.cross) (hom.identity 1))
        (hom.tensor (a := 1) (b := 1) (c := 2) (d := 0) (hom.identity 1) (hom.cap))) =
      (hom.stack (a := 3) (b := 3) (c := 1)
        (hom.tensor (a := 1) (b := 1) (c := 2) (d := 2) (hom.identity 1) (hom.cross))
        (hom.tensor (a := 2) (b := 0) (c := 1) (d := 1) (hom.cap) (hom.identity 1))) := by
  simpa only [P.map_stack, P.map_tensor, P.map_cross, P.map_identity, P.map_cap] using P.valid _ _ _ member

theorem token_one [Ring A]
    (member : ⟨_, (raw.token 1),
      (raw.identity 1)⟩ ∈ relations) :
    (hom.token 1) =
      (hom.identity 1) := by
  simpa only [P.map_token, P.map_identity] using P.valid _ _ _ member

theorem token_linear [Field K] [Ring A] [Algebra K A] (k l : K) (a b : A)
    (member : ⟨_, (raw.token (k • a + l • b)),
      (raw.add (raw.scale k (raw.token a)) (raw.scale l (raw.token b)))⟩ ∈ relations) :
    (hom.token (k • a + l • b)) =
      (hom.add (hom.scale k (hom.token a)) (hom.scale l (hom.token b))) := by
  simpa only [P.map_token, P.map_add, P.map_scale] using P.valid _ _ _ member

theorem token_mul [Ring A] (a b : A)
    (member : ⟨_, (raw.stack (a := 1) (b := 1) (c := 1) (raw.token b) (raw.token a)),
      (raw.token (a * b))⟩ ∈ relations) :
    (hom.stack (a := 1) (b := 1) (c := 1) (hom.token b) (hom.token a)) =
      (hom.token (a * b)) := by
  simpa only [P.map_stack, P.map_token] using P.valid _ _ _ member

theorem token_cross (a : A)
    (member : ⟨_, (raw.stack (a := 2) (b := 2) (c := 2)
        (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.token a) (raw.identity 1)) (raw.cross)),
      (raw.stack (a := 2) (b := 2) (c := 2) (raw.cross)
        (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.identity 1) (raw.token a)))⟩ ∈ relations) :
    (hom.stack (a := 2) (b := 2) (c := 2)
        (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.token a) (hom.identity 1)) (hom.cross)) =
      (hom.stack (a := 2) (b := 2) (c := 2) (hom.cross)
        (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.identity 1) (hom.token a))) := by
  simpa only [P.map_stack, P.map_tensor, P.map_token, P.map_identity, P.map_cross] using P.valid _ _ _ member

theorem token_cap (star : A → A) (a : A)
    (member : ⟨_, (raw.stack (a := 2) (b := 2) (c := 0)
        (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.token a) (raw.identity 1)) (raw.cap)),
      (raw.stack (a := 2) (b := 2) (c := 0)
        (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.identity 1) (raw.token (star a))) (raw.cap))⟩ ∈ relations) :
    (hom.stack (a := 2) (b := 2) (c := 0)
        (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.token a) (hom.identity 1)) (hom.cap)) =
      (hom.stack (a := 2) (b := 2) (c := 0)
        (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.identity 1) (hom.token (star a))) (hom.cap)) := by
  simpa only [P.map_stack, P.map_tensor, P.map_token, P.map_identity, P.map_cap] using P.valid _ _ _ member

theorem dot_cross [Field K] {ι : Type*} (basis dual : ι → A) (indices : List ι) (star : A → A)
    (member : ⟨_, (raw.add (raw.stack (raw.cross) (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.dot) (raw.identity 1)))
        (raw.scale (-1) (raw.stack (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.identity 1) (raw.dot)) (raw.cross)))),
      (raw.add (raw.ordinaryTeleporter basis dual indices) (raw.scale (-1) (raw.bentTeleporter basis dual indices star)))⟩ ∈ relations) :
    (hom.add (hom.stack (hom.cross) (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.dot) (hom.identity 1)))
        (hom.scale (-1) (hom.stack (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.identity 1) (hom.dot)) (hom.cross)))) =
      (hom.add (hom.ordinaryTeleporter basis dual indices) (hom.scale (-1) (hom.bentTeleporter basis dual indices star))) := by
  simpa only [P.map_add, P.map_stack, P.map_cross, P.map_tensor, P.map_dot, P.map_identity, P.map_scale, DiagramOperations.ordinaryTeleporter, DiagramOperations.bentTeleporter, P.map_sum, List.map_map, Function.comp_def, P.map_token, P.map_cap, P.map_cup] using P.valid _ _ _ member

theorem dot_cap [Field K]
    (member : ⟨_, (raw.stack (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.dot) (raw.identity 1)) (raw.cap)),
      (raw.scale (-1) (raw.stack (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.identity 1) (raw.dot)) (raw.cap)))⟩ ∈ relations) :
    (hom.stack (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.dot) (hom.identity 1)) (hom.cap)) =
      (hom.scale (-1) (hom.stack (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.identity 1) (hom.dot)) (hom.cap))) := by
  simpa only [P.map_stack, P.map_tensor, P.map_dot, P.map_identity, P.map_cap, P.map_scale] using P.valid _ _ _ member

theorem dot_token (a : A)
    (member : ⟨_, (raw.stack (a := 1) (b := 1) (c := 1) (raw.dot) (raw.token a)),
      (raw.stack (a := 1) (b := 1) (c := 1) (raw.token a) (raw.dot))⟩ ∈ relations) :
    (hom.stack (a := 1) (b := 1) (c := 1) (hom.dot) (hom.token a)) =
      (hom.stack (a := 1) (b := 1) (c := 1) (hom.token a) (hom.dot)) := by
  simpa only [P.map_stack, P.map_dot, P.map_token] using P.valid _ _ _ member

end RuleProjection

end AffineFrobeniusBrauerPresentation

noncomputable def AffineFrobeniusBrauerPresentation : (∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A]
  (F : _root_.SymmetricInvolutiveFrobeniusData K A),
  let grading := F.1
  let trace := F.2.1
  let star := F.2.2.1
  letI : Module.Finite K A := F.2.2.2.2.1
  let internal := F.2.2.2.2.2.1
  let pairing := LinearMap.compr₂ (LinearMap.mul K A) trace
  let nondegenerate := F.2.2.2.2.2.2.2.2.1
  let componentBasis := fun p : ZMod 2 => Module.finBasis K (grading p)
  let Index := Σ p : ZMod 2, Fin (Module.finrank K (grading p))
  let basis : Module.Basis Index K A := DirectSum.IsInternal.collectedBasis internal componentBasis
  let dual : Index → A := fun i =>
    (LinearMap.BilinForm.toDual pairing nondegenerate).symm (basis.coord i)
  let indices : List Index := Finset.toList (Finset.univ : Finset Index)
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
  let part {H : Boundary → Type _} (op : Operations H) {b : Boundary} (p : Bool) (f : H b) : H b :=
    if p then odd op f else add op f (scale op (-1) (odd op f))
  let shift {H : Boundary → Type _} {a b c d : Nat} (h : a = c) (k : b = d)
      (f : H (a, b)) : H (c, d) :=
    Eq.mp (congrArg (fun n => H (n, d)) h) (Eq.mp (congrArg (fun n => H (a, n)) k) f)
  -- The ordinary teleporter has its left token above its right token.
  let ordinaryTeleporter {H : Boundary → Type _} (op : Operations H) : H (2, 2) :=
    List.foldr (add op) (zero op (2, 2))
      (List.map (fun i => tensor op (token op (basis i)) (token op (dual i))) indices)
  -- Expand the sideways endpoints of (3.10) on the left legs of the cap and cup.
  let bentTeleporter {H : Boundary → Type _} (op : Operations H) : H (2, 2) :=
    List.foldr (add op) (zero op (2, 2))
      (List.map (fun i =>
        stack op (stack op (tensor op (token op (dual i)) (identity op 1)) (cap op))
          (stack op (cup op) (tensor op (token op (star (basis i))) (identity op 1)))) indices)
  let Equation (H : Boundary → Type _) := Σ b : Boundary, H b × H b
  let equation {H : Boundary → Type _} {b : Boundary} (left right : H b) : Equation H :=
    ⟨b, left, right⟩
  let rules {H : Boundary → Type _} (op : Operations H) : List (Set (Equation H)) :=
    [
      -- Vector space
      Set.range (fun (args : Σ b : Boundary, H b × H b × H b) =>
        match args with
        | ⟨b, f, g, h⟩ => equation (add op (add op f g) h)
            (add op f (add op g h))),
      Set.range (fun (args : Σ b : Boundary, H b × H b) =>
        match args with
        | ⟨b, f, g⟩ => equation (add op f g)
            (add op g f)),
      Set.range (fun (args : Σ b : Boundary, H b) =>
        match args with
        | ⟨b, f⟩ => equation (add op f (zero op b))
            f),
      Set.range (fun (args : Σ b : Boundary, H b) =>
        match args with
        | ⟨b, f⟩ => equation (add op f (scale op (-1) f))
            (zero op b)),
      Set.range (fun (args : Σ b : Boundary, H b) =>
        match args with
        | ⟨b, f⟩ => equation (scale op 1 f)
            f),
      Set.range (fun (args : Σ b : Boundary, H b) =>
        match args with
        | ⟨b, f⟩ => equation (scale op 0 f)
            (zero op b)),
      Set.range (fun (args : K × (Σ b : Boundary, H b)) =>
        match args with
        | ⟨k, ⟨b, f⟩⟩ => equation (scale op k (zero op b))
            (zero op b)),
      Set.range (fun (args : K × K × (Σ b : Boundary, H b)) =>
        match args with
        | ⟨k, l, ⟨b, f⟩⟩ => equation (scale op (k * l) f)
            (scale op k (scale op l f))),
      Set.range (fun (args : K × K × (Σ b : Boundary, H b)) =>
        match args with
        | ⟨k, l, ⟨b, f⟩⟩ => equation (scale op (k + l) f)
            (add op (scale op k f) (scale op l f))),
      Set.range (fun (args : K × (Σ b : Boundary, H b × H b)) =>
        match args with
        | ⟨k, ⟨b, f, g⟩⟩ => equation (scale op k (add op f g))
            (add op (scale op k f) (scale op k g))),
      -- Odd projection
      Set.range (fun (args : Boundary) =>
        match args with
        | b => equation (odd op (zero op b))
            (zero op b)),
      Set.range (fun (args : Σ b : Boundary, H b × H b) =>
        match args with
        | ⟨b, f, g⟩ => equation (odd op (add op f g))
            (add op (odd op f) (odd op g))),
      Set.range (fun (args : K × (Σ b : Boundary, H b)) =>
        match args with
        | ⟨k, ⟨b, f⟩⟩ => equation (odd op (scale op k f))
            (scale op k (odd op f))),
      Set.range (fun (args : Σ b : Boundary, H b) =>
        match args with
        | ⟨b, f⟩ => equation (odd op (odd op f))
            (odd op f)),
      -- Strict category and bilinearity
      Set.range (fun (args : Σ b : Boundary, H b) =>
        match args with
        | ⟨⟨a, b⟩, f⟩ => equation (stack op (identity op a) f)
            f),
      Set.range (fun (args : Σ b : Boundary, H b) =>
        match args with
        | ⟨⟨a, b⟩, f⟩ => equation (stack op f (identity op b))
            f),
      Set.range (fun (args : Σ a b c d : Nat, H (a, b) × H (b, c) × H (c, d)) =>
        match args with
        | ⟨a, b, c, d, f, g, h⟩ => equation (stack op (stack op f g) h)
            (stack op f (stack op g h))),
      Set.range (fun (args : Nat × Nat) =>
        match args with
        | ⟨a, b⟩ => equation (tensor op (identity op a) (identity op b))
            (identity op (a + b))),
      Set.range (fun (args : Σ b : Boundary, H b) =>
        match args with
        | ⟨⟨a, b⟩, f⟩ => equation (shift (Nat.zero_add a) (Nat.zero_add b) (tensor op (identity op 0) f))
            f),
      Set.range (fun (args : Σ b : Boundary, H b) =>
        match args with
        | ⟨⟨a, b⟩, f⟩ => equation (tensor op f (identity op 0))
            f),
      Set.range (fun (args : Σ a b c d e f : Nat, H (a, b) × H (c, d) × H (e, f)) =>
        match args with
        | ⟨a, b, c, d, e, f, x, y, z⟩ => equation (shift (Nat.add_assoc a c e) (Nat.add_assoc b d f) (tensor op (tensor op x y) z))
            (tensor op x (tensor op y z))),
      Set.range (fun (args : Σ a b c : Nat, H (b, c)) =>
        match args with
        | ⟨a, b, c, g⟩ => equation (stack op (zero op (a, b)) g)
            (zero op (a, c))),
      Set.range (fun (args : Σ a b c : Nat, H (a, b)) =>
        match args with
        | ⟨a, b, c, f⟩ => equation (stack op f (zero op (b, c)))
            (zero op (a, c))),
      Set.range (fun (args : Σ a b c : Nat, H (a, b) × H (a, b) × H (b, c)) =>
        match args with
        | ⟨a, b, c, f, f', g⟩ => equation (stack op (add op f f') g)
            (add op (stack op f g) (stack op f' g))),
      Set.range (fun (args : Σ a b c : Nat, H (a, b) × H (b, c) × H (b, c)) =>
        match args with
        | ⟨a, b, c, f, g, g'⟩ => equation (stack op f (add op g g'))
            (add op (stack op f g) (stack op f g'))),
      Set.range (fun (args : Σ a b c : Nat, K × H (a, b) × H (b, c)) =>
        match args with
        | ⟨a, b, c, k, f, g⟩ => equation (stack op (scale op k f) g)
            (scale op k (stack op f g))),
      Set.range (fun (args : Σ a b c : Nat, K × H (a, b) × H (b, c)) =>
        match args with
        | ⟨a, b, c, k, f, g⟩ => equation (stack op f (scale op k g))
            (scale op k (stack op f g))),
      Set.range (fun (args : Σ a b c : Nat, Bool × Bool × H (a, b) × H (b, c)) =>
        match args with
        | ⟨a, b, c, p, q, f, g⟩ => equation (odd op (stack op (part op p f) (part op q g)))
            (if Bool.xor p q then (stack op (part op p f) (part op q g)) else (zero op (a, c)))),
      Set.range (fun (args : Σ a b c d : Nat, H (c, d)) =>
        match args with
        | ⟨a, b, c, d, g⟩ => equation (tensor op (zero op (a, b)) g)
            (zero op (a + c, b + d))),
      Set.range (fun (args : Σ a b c d : Nat, H (a, b)) =>
        match args with
        | ⟨a, b, c, d, f⟩ => equation (tensor op f (zero op (c, d)))
            (zero op (a + c, b + d))),
      Set.range (fun (args : Σ a b c d : Nat, H (a, b) × H (a, b) × H (c, d)) =>
        match args with
        | ⟨a, b, c, d, f, f', g⟩ => equation (tensor op (add op f f') g)
            (add op (tensor op f g) (tensor op f' g))),
      Set.range (fun (args : Σ a b c d : Nat, H (a, b) × H (c, d) × H (c, d)) =>
        match args with
        | ⟨a, b, c, d, f, g, g'⟩ => equation (tensor op f (add op g g'))
            (add op (tensor op f g) (tensor op f g'))),
      Set.range (fun (args : Σ a b c d : Nat, K × H (a, b) × H (c, d)) =>
        match args with
        | ⟨a, b, c, d, k, f, g⟩ => equation (tensor op (scale op k f) g)
            (scale op k (tensor op f g))),
      Set.range (fun (args : Σ a b c d : Nat, K × H (a, b) × H (c, d)) =>
        match args with
        | ⟨a, b, c, d, k, f, g⟩ => equation (tensor op f (scale op k g))
            (scale op k (tensor op f g))),
      Set.range (fun (args : Σ a b c d : Nat, Bool × Bool × H (a, b) × H (c, d)) =>
        match args with
        | ⟨a, b, c, d, p, q, f, g⟩ => equation (odd op (tensor op (part op p f) (part op q g)))
            (if Bool.xor p q then (tensor op (part op p f) (part op q g)) else (zero op (a + c, b + d)))),
      -- Superinterchange and generator degrees
      Set.range (fun (args : Nat) =>
        match args with
        | n => equation (odd op (identity op n))
            (zero op (n, n))),
      Set.range (fun (args : Σ a b c d e f : Nat, Bool × Bool × Bool × Bool × H (a, b) × H (b, c) × H (d, e) × H (e, f)) =>
        match args with
        | ⟨a, b, c, d, e, f, p, q, r, s, x, y, z, w⟩ => equation (stack op (tensor op (part op p x) (part op r z)) (tensor op (part op q y) (part op s w)))
            (scale op (if p && s then -1 else 1) (tensor op (stack op (part op p x) (part op q y)) (stack op (part op r z) (part op s w))))),
      Set.range (fun (args : Unit) =>
        match args with
        | _ => equation (odd op (cup op))
            (zero op (0, 2))),
      Set.range (fun (args : Unit) =>
        match args with
        | _ => equation (odd op (cap op))
            (zero op (2, 0))),
      Set.range (fun (args : Unit) =>
        match args with
        | _ => equation (odd op (cross op))
            (zero op (2, 2))),
      Set.range (fun (args : Unit) =>
        match args with
        | _ => equation (odd op (dot op))
            (zero op (1, 1))),
      Set.range (fun (args : Σ p : ZMod 2, ↥(grading p)) =>
        match args with
        | ⟨p, a⟩ => equation (odd op (token op a.1))
            (if p = 1 then (token op a.1) else (zero op (1, 1)))),
      -- (3.1)
      Set.range (fun (args : Unit) =>
        match args with
        | _ => equation (stack op (a := 2) (b := 2) (c := 2) (cross op) (cross op))
            (identity op 2)),
      Set.range (fun (args : Unit) =>
        match args with
        | _ => equation (stack op (a := 3) (b := 3) (c := 3) (stack op (a := 3) (b := 3) (c := 3) (tensor op (a := 2) (b := 2) (c := 1) (d := 1) (cross op) (identity op 1)) (tensor op (a := 1) (b := 1) (c := 2) (d := 2) (identity op 1) (cross op))) (tensor op (a := 2) (b := 2) (c := 1) (d := 1) (cross op) (identity op 1)))
            (stack op (a := 3) (b := 3) (c := 3) (stack op (a := 3) (b := 3) (c := 3) (tensor op (a := 1) (b := 1) (c := 2) (d := 2) (identity op 1) (cross op)) (tensor op (a := 2) (b := 2) (c := 1) (d := 1) (cross op) (identity op 1))) (tensor op (a := 1) (b := 1) (c := 2) (d := 2) (identity op 1) (cross op)))),
      Set.range (fun (args : Unit) =>
        match args with
        | _ => equation (stack op (a := 1) (b := 3) (c := 1) (tensor op (a := 0) (b := 2) (c := 1) (d := 1) (cup op) (identity op 1)) (tensor op (a := 1) (b := 1) (c := 2) (d := 0) (identity op 1) (cap op)))
            (identity op 1)),
      Set.range (fun (args : Unit) =>
        match args with
        | _ => equation (stack op (a := 1) (b := 3) (c := 1) (tensor op (a := 1) (b := 1) (c := 0) (d := 2) (identity op 1) (cup op)) (tensor op (a := 2) (b := 0) (c := 1) (d := 1) (cap op) (identity op 1)))
            (identity op 1)),
      Set.range (fun (args : Unit) =>
        match args with
        | _ => equation (stack op (a := 2) (b := 2) (c := 0) (cross op) (cap op))
            (cap op)),
      Set.range (fun (args : Unit) =>
        match args with
        | _ => equation (stack op (a := 3) (b := 3) (c := 1) (tensor op (a := 2) (b := 2) (c := 1) (d := 1) (cross op) (identity op 1)) (tensor op (a := 1) (b := 1) (c := 2) (d := 0) (identity op 1) (cap op)))
            (stack op (a := 3) (b := 3) (c := 1) (tensor op (a := 1) (b := 1) (c := 2) (d := 2) (identity op 1) (cross op)) (tensor op (a := 2) (b := 0) (c := 1) (d := 1) (cap op) (identity op 1)))),
      -- (3.2)
      Set.range (fun (args : Unit) =>
        match args with
        | _ => equation (token op 1)
            (identity op 1)),
      Set.range (fun (args : K × K × A × A) =>
        match args with
        | ⟨k, l, a, b⟩ => equation (token op (k • a + l • b))
            (add op (scale op k (token op a)) (scale op l (token op b)))),
      Set.range (fun (args : A × A) =>
        match args with
        | ⟨a, b⟩ => equation (stack op (a := 1) (b := 1) (c := 1) (token op b) (token op a))
            (token op (a * b))),
      Set.range (fun (args : A) =>
        match args with
        | a => equation (stack op (a := 2) (b := 2) (c := 2) (tensor op (a := 1) (b := 1) (c := 1) (d := 1) (token op a) (identity op 1)) (cross op))
            (stack op (a := 2) (b := 2) (c := 2) (cross op) (tensor op (a := 1) (b := 1) (c := 1) (d := 1) (identity op 1) (token op a)))),
      Set.range (fun (args : A) =>
        match args with
        | a => equation (stack op (a := 2) (b := 2) (c := 0) (tensor op (a := 1) (b := 1) (c := 1) (d := 1) (token op a) (identity op 1)) (cap op))
            (stack op (a := 2) (b := 2) (c := 0) (tensor op (a := 1) (b := 1) (c := 1) (d := 1) (identity op 1) (token op (star a))) (cap op))),
      -- (3.10) With bottom-to-top stacking, subtract the lower-right input dot.
      Set.range (fun (_ : Unit) =>
        let dotOnUpperLeft : H (2, 2) :=
          stack op (cross op)
            (tensor op (a := 1) (b := 1) (c := 1) (d := 1) (dot op) (identity op 1))
        let dotOnLowerRight : H (2, 2) :=
          stack op
            (tensor op (a := 1) (b := 1) (c := 1) (d := 1) (identity op 1) (dot op))
            (cross op)
        equation (add op dotOnUpperLeft (scale op (-1) dotOnLowerRight))
          (add op (ordinaryTeleporter op) (scale op (-1) (bentTeleporter op)))),
      -- (3.11) Cap slide
      Set.range (fun (_ : Unit) =>
        let dotOnLeft : H (2, 2) :=
          tensor op (a := 1) (b := 1) (c := 1) (d := 1)
            (dot op) (identity op 1)
        let dotOnRight : H (2, 2) :=
          tensor op (a := 1) (b := 1) (c := 1) (d := 1)
            (identity op 1) (dot op)
        let capAfterLeftDot : H (2, 0) := stack op dotOnLeft (cap op)
        let capAfterRightDot : H (2, 0) := stack op dotOnRight (cap op)
        equation capAfterLeftDot (scale op (-1) capAfterRightDot)),
      Set.range (fun (args : A) =>
        match args with
        | a => equation (stack op (a := 1) (b := 1) (c := 1) (dot op) (token op a))
            (stack op (a := 1) (b := 1) (c := 1) (token op a) (dot op)))]
  let definingRelations : Set (Equation Raw) := {e |
    ∃ family ∈ rules make, e ∈ family}
  let compatible (S : ∀ b : Boundary, Setoid (Raw b)) : Prop :=
    (∀ (o : Operation) (x y : ∀ i : Inputs o, Raw (SortOf o i)),
      (∀ i, (S (SortOf o i)).r (x i) (y i)) →
        (S (shape o).1).r (make o x) (make o y)) ∧
    (∀ e ∈ definingRelations, (S e.1).r e.2.1 e.2.2)
  let related (b : Boundary) (x y : Raw b) : Prop :=
    ∀ S : ∀ b : Boundary, Setoid (Raw b), compatible S → (S b).r x y
  let diagramSetoid (b : Boundary) : Setoid (Raw b) :=
    ⟨related b, ⟨
      fun x S _ => (S b).iseqv.refl x,
      fun h S hS => (S b).iseqv.symm (h S hS),
      fun h h' S hS => (S b).iseqv.trans (h S hS) (h' S hS)⟩⟩
  let Hom (b : Boundary) := Quotient (diagramSetoid b)
  let diagram {b : Boundary} (t : Raw b) : Hom b := Quotient.mk (diagramSetoid b) t
  Σ apply : Operations Hom,
    PLift (
      (∀ (o : Operation) (x : ∀ i : Inputs o, Raw (SortOf o i)),
        apply o (fun i => diagram (x i)) = diagram (make o x)) ∧
      (∀ e ∈ definingRelations, diagram e.2.1 = diagram e.2.2) ∧
      (∀ (b : Boundary) (f g : Raw b),
        diagram f = diagram g ↔
          ∀ S : ∀ b : Boundary, Setoid (Raw b), compatible S → (S b).r f g) ∧
      (∀ (b : Boundary) (f : Hom b), ∃ t : Raw b, diagram t = f) ∧
      (∀ i : Index, basis i ∈ grading i.1) ∧
      (∀ i j : Index, trace (dual i * basis j) =
        @ite K (j = i) (Classical.propDecidable (j = i)) 1 0))) :=
(fun K A _ _ _ F => by
  classical
  intro grading trace star internal pairing nondegenerate componentBasis Index basis dual indices
  intro Boundary GeneratingArrow LinearOperation GluingOperation Operation shape Inputs SortOf
  intro Tree inspect Raw make Operations identity cup cap cross dot token zero scale add odd
  intro stack tensor part shift ordinaryTeleporter bentTeleporter Equation equation rules
  intro definingRelations compatible related diagramSetoid Hom diagram
  letI : Module.Finite K A := F.2.2.2.2.1
  let apply : Operations Hom := fun o x => diagram (make o (fun i => Quotient.out (x i)))
  refine ⟨apply, PLift.up ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (show ∀ (o : Operation) (x : ∀ i : Inputs o, Raw (SortOf o i)),
        apply o (fun i => diagram (x i)) = diagram (make o x) from by
      intro o x
      apply Quotient.sound
      intro S hS
      apply hS.1
      intro i
      have h : diagram (Quotient.out (diagram (x i))) = diagram (x i) :=
        Quotient.out_eq (diagram (x i))
      exact (Quotient.exact h : related (SortOf o i) _ _) S hS)
  · exact (show ∀ e ∈ definingRelations, diagram e.2.1 = diagram e.2.2 from by
      intro e he
      apply Quotient.sound
      exact fun S hS => hS.2 e he)
  · exact (show ∀ (b : Boundary) (f g : Raw b),
        diagram f = diagram g ↔
          ∀ S : ∀ b : Boundary, Setoid (Raw b), compatible S → (S b).r f g from
      fun b f g => ⟨
        fun h => (Quotient.exact h : related b f g),
        fun h => Quotient.sound (s := diagramSetoid b) (a := f) (b := g) h⟩)
  · exact (show ∀ (b : Boundary) (f : Hom b), ∃ t : Raw b, diagram t = f from
      fun _ f => ⟨Quotient.out f, Quotient.out_eq f⟩)
  · exact (show ∀ i : Index, basis i ∈ grading i.1 from
      DirectSum.IsInternal.collectedBasis_mem internal componentBasis)
  · exact (show ∀ i j : Index, trace (dual i * basis j) =
        @ite K (j = i) (Classical.propDecidable (j = i)) 1 0 from by
      intro i j
      change pairing ((LinearMap.BilinForm.toDual pairing nondegenerate).symm (basis.coord i))
        (basis j) = _
      rw [LinearMap.BilinForm.apply_toDual_symm_apply, Module.Basis.coord_apply]
      by_cases h : j = i
      · subst j
        simp
      · simp [Module.Basis.repr_self, h]))

#print axioms AffineFrobeniusBrauerPresentation
#print axioms AffineFrobeniusBrauerPresentation.DiagramOperations.module
