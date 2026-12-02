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

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
def shift {H : Nat × Nat → Type*} {a b c d : Nat} (h : a = c) (k : b = d)
    (f : H (a, b)) : H (c, d) :=
  Eq.mp (congrArg (fun n => H (n, d)) h) (Eq.mp (congrArg (fun n => H (a, n)) k) f)

set_option maxHeartbeats 2000000 in
def DiagramOperations.part [One K] [Neg K] {H : Nat × Nat → Type*}
    (op : DiagramOperations K A H) {b : Nat × Nat} (p : Bool) (f : H b) : H b :=
  if p then op.odd f else op.add f (op.scale (-1) (op.odd f))

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
theorem map_shift {a b c d : Nat} (h : a = c) (k : b = d) (f : Raw (a, b)) :
    diagram (shift h k f) = shift h k (diagram f) := by
  cases h
  cases k
  rfl

set_option maxHeartbeats 2000000 in
include P in
theorem map_part [One K] [Neg K] {b : Nat × Nat} (p : Bool) (f : Raw b) :
    diagram (raw.part p f) = hom.part p (diagram f) := by
  cases p <;> simp [DiagramOperations.part, P.map_odd, P.map_add, P.map_scale]

set_option maxHeartbeats 2000000 in
include P in
theorem map_sum {b : Nat × Nat} (xs : List (Raw b)) :
    diagram (xs.foldr raw.add (raw.zero b)) =
      (xs.map (fun f => diagram f)).foldr hom.add (hom.zero b) := by
  induction xs with
  | nil => exact P.map_zero b
  | cons f xs ih => simp only [List.foldr_cons, List.map_cons, P.map_add, ih]

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
def DiagramOperations.ordinaryTeleporter {H : Nat × Nat → Type*} {ι : Type*}
    (op : DiagramOperations K A H) (basis dual : ι → A) (indices : List ι) : H (2, 2) :=
  (indices.map fun i => op.tensor (op.token (basis i)) (op.token (dual i))).foldr
    op.add (op.zero (2, 2))

set_option maxHeartbeats 2000000 in
def DiagramOperations.bentTeleporter {H : Nat × Nat → Type*} {ι : Type*}
    (op : DiagramOperations K A H) (basis dual : ι → A) (indices : List ι)
    (star : A → A) : H (2, 2) :=
  (indices.map fun i =>
    op.stack (op.stack (op.tensor (op.token (dual i)) (op.identity 1)) op.cap)
      (op.stack op.cup (op.tensor (op.token (star (basis i))) (op.identity 1)))).foldr
    op.add (op.zero (2, 2))

namespace RuleProjection

variable (P : RuleProjection raw hom diagram relations)
set_option maxHeartbeats 2000000 in
include P


set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
theorem add_comm (b : Nat × Nat)
    (member : ∀ (f g : Raw b),
      ⟨_, (raw.add f g),
      (raw.add g f)⟩ ∈ relations) (f g : Hom b) :
    (hom.add f g) =
      (hom.add g f) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_add] using P.valid _ _ _ (member f g)

set_option maxHeartbeats 2000000 in
theorem add_zero (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.add f (raw.zero b)),
      f⟩ ∈ relations) (f : Hom b) :
    (hom.add f (hom.zero b)) =
      f := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_add, P.map_zero] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem add_neg [Field K] (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.add f (raw.scale (-1) f)),
      (raw.zero b)⟩ ∈ relations) (f : Hom b) :
    (hom.add f (hom.scale (-1) f)) =
      (hom.zero b) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_add, P.map_scale, P.map_zero] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem one_scale [Field K] (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.scale 1 f),
      f⟩ ∈ relations) (f : Hom b) :
    (hom.scale 1 f) =
      f := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_scale] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem zero_scale [Field K] (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.scale 0 f),
      (raw.zero b)⟩ ∈ relations) (f : Hom b) :
    (hom.scale 0 f) =
      (hom.zero b) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_scale, P.map_zero] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem scale_zero (k : K) (b : Nat × Nat)
    (member : ⟨b, (raw.scale k (raw.zero b)),
      (raw.zero b)⟩ ∈ relations) :
    (hom.scale k (hom.zero b)) =
      (hom.zero b) := by
  simpa only [P.map_scale, P.map_zero] using P.valid b _ _ member

set_option maxHeartbeats 2000000 in
theorem mul_scale [Field K] (k l : K) (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.scale (k * l) f),
      (raw.scale k (raw.scale l f))⟩ ∈ relations) (f : Hom b) :
    (hom.scale (k * l) f) =
      (hom.scale k (hom.scale l f)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_scale] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem add_scale [Field K] (k l : K) (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.scale (k + l) f),
      (raw.add (raw.scale k f) (raw.scale l f))⟩ ∈ relations) (f : Hom b) :
    (hom.scale (k + l) f) =
      (hom.add (hom.scale k f) (hom.scale l f)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_scale, P.map_add] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem scale_add (k : K) (b : Nat × Nat)
    (member : ∀ (f g : Raw b),
      ⟨_, (raw.scale k (raw.add f g)),
      (raw.add (raw.scale k f) (raw.scale k g))⟩ ∈ relations) (f g : Hom b) :
    (hom.scale k (hom.add f g)) =
      (hom.add (hom.scale k f) (hom.scale k g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_scale, P.map_add] using P.valid _ _ _ (member f g)

set_option maxHeartbeats 2000000 in
theorem odd_zero (b : Nat × Nat)
    (member : ⟨_, (raw.odd (raw.zero b)),
      (raw.zero b)⟩ ∈ relations) :
    (hom.odd (hom.zero b)) =
      (hom.zero b) := by
  simpa only [P.map_odd, P.map_zero] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem odd_add (b : Nat × Nat)
    (member : ∀ (f g : Raw b),
      ⟨_, (raw.odd (raw.add f g)),
      (raw.add (raw.odd f) (raw.odd g))⟩ ∈ relations) (f g : Hom b) :
    (hom.odd (hom.add f g)) =
      (hom.add (hom.odd f) (hom.odd g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_odd, P.map_add] using P.valid _ _ _ (member f g)

set_option maxHeartbeats 2000000 in
theorem odd_scale (k : K) (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.odd (raw.scale k f)),
      (raw.scale k (raw.odd f))⟩ ∈ relations) (f : Hom b) :
    (hom.odd (hom.scale k f)) =
      (hom.scale k (hom.odd f)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_odd, P.map_scale] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem odd_odd (b : Nat × Nat)
    (member : ∀ (f : Raw b),
      ⟨_, (raw.odd (raw.odd f)),
      (raw.odd f)⟩ ∈ relations) (f : Hom b) :
    (hom.odd (hom.odd f)) =
      (hom.odd f) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_odd] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem identity_stack (a b : Nat)
    (member : ∀ (f : Raw (a, b)),
      ⟨_, (raw.stack (raw.identity a) f),
      f⟩ ∈ relations) (f : Hom (a, b)) :
    (hom.stack (hom.identity a) f) =
      f := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_stack, P.map_identity] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem stack_identity (a b : Nat)
    (member : ∀ (f : Raw (a, b)),
      ⟨_, (raw.stack f (raw.identity b)),
      f⟩ ∈ relations) (f : Hom (a, b)) :
    (hom.stack f (hom.identity b)) =
      f := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_stack, P.map_identity] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
theorem tensor_identity_identity (a b : Nat)
    (member : ⟨_, (raw.tensor (raw.identity a) (raw.identity b)),
      (raw.identity (a + b))⟩ ∈ relations) :
    (hom.tensor (hom.identity a) (hom.identity b)) =
      (hom.identity (a + b)) := by
  simpa only [P.map_tensor, P.map_identity] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem identity_tensor (a b : Nat)
    (member : ∀ (f : Raw (a, b)),
      ⟨_, (shift (Nat.zero_add a) (Nat.zero_add b) (raw.tensor (raw.identity 0) f)),
      f⟩ ∈ relations) (f : Hom (a, b)) :
    (shift (Nat.zero_add a) (Nat.zero_add b) (hom.tensor (hom.identity 0) f)) =
      f := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_tensor, P.map_identity, map_shift] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
theorem tensor_identity (a b : Nat)
    (member : ∀ (f : Raw (a, b)),
      ⟨_, (raw.tensor f (raw.identity 0)),
      f⟩ ∈ relations) (f : Hom (a, b)) :
    (hom.tensor f (hom.identity 0)) =
      f := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_tensor, P.map_identity] using P.valid _ _ _ (member f)

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
theorem zero_stack (a b c : Nat)
    (member : ∀ (g : Raw (b, c)),
      ⟨(a, c), (raw.stack (raw.zero (a, b)) g),
      (raw.zero (a, c))⟩ ∈ relations) (g : Hom (b, c)) :
    (hom.stack (hom.zero (a, b)) g) =
      (hom.zero (a, c)) := by
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_stack, P.map_zero] using P.valid (a, c) _ _ (member g)

set_option maxHeartbeats 2000000 in
theorem stack_zero (a b c : Nat)
    (member : ∀ (f : Raw (a, b)),
      ⟨(a, c), (raw.stack f (raw.zero (b, c))),
      (raw.zero (a, c))⟩ ∈ relations) (f : Hom (a, b)) :
    (hom.stack f (hom.zero (b, c))) =
      (hom.zero (a, c)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_stack, P.map_zero] using P.valid (a, c) _ _ (member f)

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
theorem scale_stack (a b c : Nat) (k : K)
    (member : ∀ (f : Raw (a, b)) (g : Raw (b, c)),
      ⟨_, (raw.stack (raw.scale k f) g),
      (raw.scale k (raw.stack f g))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (b, c)) :
    (hom.stack (hom.scale k f) g) =
      (hom.scale k (hom.stack f g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_stack, P.map_scale] using P.valid _ _ _ (member f g)

set_option maxHeartbeats 2000000 in
theorem stack_scale (a b c : Nat) (k : K)
    (member : ∀ (f : Raw (a, b)) (g : Raw (b, c)),
      ⟨_, (raw.stack f (raw.scale k g)),
      (raw.scale k (raw.stack f g))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (b, c)) :
    (hom.stack f (hom.scale k g)) =
      (hom.scale k (hom.stack f g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_stack, P.map_scale] using P.valid _ _ _ (member f g)

set_option maxHeartbeats 2000000 in
theorem odd_stack_parts [Field K] (a b c : Nat) (p q : Bool)
    (member : ∀ (f : Raw (a, b)) (g : Raw (b, c)),
      ⟨_, (raw.odd (raw.stack (raw.part p f) (raw.part q g))),
      (if Bool.xor p q then (raw.stack (raw.part p f) (raw.part q g)) else (raw.zero (a, c)))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (b, c)) :
    (hom.odd (hom.stack (hom.part p f) (hom.part q g))) =
      (if Bool.xor p q then (hom.stack (hom.part p f) (hom.part q g)) else (hom.zero (a, c))) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_odd, P.map_stack, P.map_part, P.map_zero, apply_ite] using P.valid _ _ _ (member f g)

set_option maxHeartbeats 2000000 in
theorem zero_tensor (a b c d : Nat)
    (member : ∀ (g : Raw (c, d)),
      ⟨(a + c, b + d), (raw.tensor (raw.zero (a, b)) g),
      (raw.zero (a + c, b + d))⟩ ∈ relations) (g : Hom (c, d)) :
    (hom.tensor (hom.zero (a, b)) g) =
      (hom.zero (a + c, b + d)) := by
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_tensor, P.map_zero] using P.valid (a + c, b + d) _ _ (member g)

set_option maxHeartbeats 2000000 in
theorem tensor_zero (a b c d : Nat)
    (member : ∀ (f : Raw (a, b)),
      ⟨(a + c, b + d), (raw.tensor f (raw.zero (c, d))),
      (raw.zero (a + c, b + d))⟩ ∈ relations) (f : Hom (a, b)) :
    (hom.tensor f (hom.zero (c, d))) =
      (hom.zero (a + c, b + d)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  simpa only [P.map_tensor, P.map_zero] using P.valid (a + c, b + d) _ _ (member f)

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
theorem scale_tensor (a b c d : Nat) (k : K)
    (member : ∀ (f : Raw (a, b)) (g : Raw (c, d)),
      ⟨_, (raw.tensor (raw.scale k f) g),
      (raw.scale k (raw.tensor f g))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (c, d)) :
    (hom.tensor (hom.scale k f) g) =
      (hom.scale k (hom.tensor f g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_tensor, P.map_scale] using P.valid _ _ _ (member f g)

set_option maxHeartbeats 2000000 in
theorem tensor_scale (a b c d : Nat) (k : K)
    (member : ∀ (f : Raw (a, b)) (g : Raw (c, d)),
      ⟨_, (raw.tensor f (raw.scale k g)),
      (raw.scale k (raw.tensor f g))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (c, d)) :
    (hom.tensor f (hom.scale k g)) =
      (hom.scale k (hom.tensor f g)) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_tensor, P.map_scale] using P.valid _ _ _ (member f g)

set_option maxHeartbeats 2000000 in
theorem odd_tensor_parts [Field K] (a b c d : Nat) (p q : Bool)
    (member : ∀ (f : Raw (a, b)) (g : Raw (c, d)),
      ⟨_, (raw.odd (raw.tensor (raw.part p f) (raw.part q g))),
      (if Bool.xor p q then (raw.tensor (raw.part p f) (raw.part q g)) else (raw.zero (a + c, b + d)))⟩ ∈ relations) (f : Hom (a, b)) (g : Hom (c, d)) :
    (hom.odd (hom.tensor (hom.part p f) (hom.part q g))) =
      (if Bool.xor p q then (hom.tensor (hom.part p f) (hom.part q g)) else (hom.zero (a + c, b + d))) := by
  obtain ⟨f, rfl⟩ := P.surj _ f
  obtain ⟨g, rfl⟩ := P.surj _ g
  simpa only [P.map_odd, P.map_tensor, P.map_part, P.map_zero, apply_ite] using P.valid _ _ _ (member f g)

set_option maxHeartbeats 2000000 in
theorem odd_identity (n : Nat)
    (member : ⟨_, (raw.odd (raw.identity n)),
      (raw.zero (n, n))⟩ ∈ relations) :
    (hom.odd (hom.identity n)) =
      (hom.zero (n, n)) := by
  simpa only [P.map_odd, P.map_identity, P.map_zero] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
theorem odd_cup
    (member : ⟨_, (raw.odd (raw.cup)),
      (raw.zero (0, 2))⟩ ∈ relations) :
    (hom.odd (hom.cup)) =
      (hom.zero (0, 2)) := by
  simpa only [P.map_odd, P.map_cup, P.map_zero] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem odd_cap
    (member : ⟨_, (raw.odd (raw.cap)),
      (raw.zero (2, 0))⟩ ∈ relations) :
    (hom.odd (hom.cap)) =
      (hom.zero (2, 0)) := by
  simpa only [P.map_odd, P.map_cap, P.map_zero] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem odd_cross
    (member : ⟨_, (raw.odd (raw.cross)),
      (raw.zero (2, 2))⟩ ∈ relations) :
    (hom.odd (hom.cross)) =
      (hom.zero (2, 2)) := by
  simpa only [P.map_odd, P.map_cross, P.map_zero] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem odd_dot
    (member : ⟨_, (raw.odd (raw.dot)),
      (raw.zero (1, 1))⟩ ∈ relations) :
    (hom.odd (hom.dot)) =
      (hom.zero (1, 1)) := by
  simpa only [P.map_odd, P.map_dot, P.map_zero] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem odd_token (p : ZMod 2) (a : A)
    (member : ⟨_, (raw.odd (raw.token a)),
      (if p = 1 then (raw.token a) else (raw.zero (1, 1)))⟩ ∈ relations) :
    (hom.odd (hom.token a)) =
      (if p = 1 then (hom.token a) else (hom.zero (1, 1))) := by
  simpa only [P.map_odd, P.map_token, P.map_zero, apply_ite] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem cross_involutive
    (member : ⟨_, (raw.stack (a := 2) (b := 2) (c := 2) (raw.cross) (raw.cross)),
      (raw.identity 2)⟩ ∈ relations) :
    (hom.stack (a := 2) (b := 2) (c := 2) (hom.cross) (hom.cross)) =
      (hom.identity 2) := by
  simpa only [P.map_stack, P.map_cross, P.map_identity] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
theorem cross_cap
    (member : ⟨_, (raw.stack (a := 2) (b := 2) (c := 0) (raw.cross) (raw.cap)),
      (raw.cap)⟩ ∈ relations) :
    (hom.stack (a := 2) (b := 2) (c := 0) (hom.cross) (hom.cap)) =
      (hom.cap) := by
  simpa only [P.map_stack, P.map_cross, P.map_cap] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
theorem token_one [Ring A]
    (member : ⟨_, (raw.token 1),
      (raw.identity 1)⟩ ∈ relations) :
    (hom.token 1) =
      (hom.identity 1) := by
  simpa only [P.map_token, P.map_identity] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem token_linear [Field K] [Ring A] [Algebra K A] (k l : K) (a b : A)
    (member : ⟨_, (raw.token (k • a + l • b)),
      (raw.add (raw.scale k (raw.token a)) (raw.scale l (raw.token b)))⟩ ∈ relations) :
    (hom.token (k • a + l • b)) =
      (hom.add (hom.scale k (hom.token a)) (hom.scale l (hom.token b))) := by
  simpa only [P.map_token, P.map_add, P.map_scale] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem token_mul [Ring A] (a b : A)
    (member : ⟨_, (raw.stack (a := 1) (b := 1) (c := 1) (raw.token b) (raw.token a)),
      (raw.token (a * b))⟩ ∈ relations) :
    (hom.stack (a := 1) (b := 1) (c := 1) (hom.token b) (hom.token a)) =
      (hom.token (a * b)) := by
  simpa only [P.map_stack, P.map_token] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
theorem dot_cross [Field K] {ι : Type*} (basis dual : ι → A) (indices : List ι) (star : A → A)
    (member : ⟨_, (raw.add (raw.stack (raw.cross) (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.dot) (raw.identity 1)))
        (raw.scale (-1) (raw.stack (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.identity 1) (raw.dot)) (raw.cross)))),
      (raw.add (raw.ordinaryTeleporter basis dual indices) (raw.scale (-1) (raw.bentTeleporter basis dual indices star)))⟩ ∈ relations) :
    (hom.add (hom.stack (hom.cross) (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.dot) (hom.identity 1)))
        (hom.scale (-1) (hom.stack (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.identity 1) (hom.dot)) (hom.cross)))) =
      (hom.add (hom.ordinaryTeleporter basis dual indices) (hom.scale (-1) (hom.bentTeleporter basis dual indices star))) := by
  simpa only [P.map_add, P.map_stack, P.map_cross, P.map_tensor, P.map_dot, P.map_identity, P.map_scale, DiagramOperations.ordinaryTeleporter, DiagramOperations.bentTeleporter, P.map_sum, List.map_map, Function.comp_def, P.map_token, P.map_cap, P.map_cup] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem dot_cap [Field K]
    (member : ⟨_, (raw.stack (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.dot) (raw.identity 1)) (raw.cap)),
      (raw.scale (-1) (raw.stack (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.identity 1) (raw.dot)) (raw.cap)))⟩ ∈ relations) :
    (hom.stack (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.dot) (hom.identity 1)) (hom.cap)) =
      (hom.scale (-1) (hom.stack (hom.tensor (a := 1) (b := 1) (c := 1) (d := 1) (hom.identity 1) (hom.dot)) (hom.cap))) := by
  simpa only [P.map_stack, P.map_tensor, P.map_dot, P.map_identity, P.map_cap, P.map_scale] using P.valid _ _ _ member

set_option maxHeartbeats 2000000 in
theorem dot_token (a : A)
    (member : ⟨_, (raw.stack (a := 1) (b := 1) (c := 1) (raw.dot) (raw.token a)),
      (raw.stack (a := 1) (b := 1) (c := 1) (raw.token a) (raw.dot))⟩ ∈ relations) :
    (hom.stack (a := 1) (b := 1) (c := 1) (hom.dot) (hom.token a)) =
      (hom.stack (a := 1) (b := 1) (c := 1) (hom.token a) (hom.dot)) := by
  simpa only [P.map_stack, P.map_dot, P.map_token] using P.valid _ _ _ member

end RuleProjection

end AffineFrobeniusBrauerPresentation

