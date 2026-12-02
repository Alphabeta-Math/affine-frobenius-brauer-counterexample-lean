import BrauerCounterexample.DecoratedBrauerMatchingSet
import BrauerCounterexample.AffineFrobeniusBrauerPresentation
import BrauerCounterexample.AllAlgebraAndBasisHypotheses
import BrauerCounterexample.ComplexS3GroupAlgebraData
import Lean.Elab.Command

-- Development-only durable phase and axiom output; no export requested.
set_option stderrAsMessages false

run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"RCA_PHASE after_imports {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"RCA_PHASE before_RightTokenClosure {(← IO.monoMsNow)}"
    (← IO.getStderr).flush




/-
Alphabeta Math, A zero bubble in the affine Frobenius–Brauer basis conjecture,
p. 2, §2, equation (4), defines the actual right-token closure. The dot count
starts at zero with one identity and adds a dot above the token at each successor.
Relations (3.1), (3.2) and (3.12) of arXiv:2403.09103v2 supply the two
snakes, the token algebra and cap slide, and dot–token commutation. Pure evenness
removes the sign in the presentation's superinterchange.

For the cup slide in Lemma 3.2, (3.4), the coordinator's checked prototype is
BrauerPrototype.cup_slide_of_cap_slide in PresentedCore.lean, lines 255–270,
Apache-2.0, revision b79466287cd5dae6cd03293ff11aa8d2b8848d19.
https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/b79466287cd5dae6cd03293ff11aa8d2b8848d19/docs/research/prototypes/PresentedCore.lean#L255-L270
Its categorical mate equivalence uses a self exact pairing. The reviewed
presentation supplies operations and relation certificates, so the proof
below expands the bends as composites using those two snakes. Applying the
cap equation to the involuted label supplies the reversed mate premise by
involutivity. The three bend identities are proved on symbolic diagrams
before the registered quotient is substituted.

The confirmed source defect is in the basis claim of arXiv:2403.09103v2,
Conjecture 4.4, p. 21, with the set of Definition 4.3, p. 20. In the permitted
C[S3] example, (12) − (23) is a commutator and labels an admissible bubble
that vanishes by internal cyclicity. The augmented through-strand then gives
a zero member of the proposed basis. Equation (4) retains the actual closure
operation used in that later counterexample.
-/

namespace RightTokenClosure
open AffineFrobeniusBrauerPresentation

section
variable {K A : Type*} {H : Nat × Nat → Type*}
variable (op : DiagramOperations K A H)





set_option maxHeartbeats 2000000 in
private def Even {b : Nat × Nat} (f : H b) : Prop :=
  op.odd f = op.zero b

set_option maxHeartbeats 2000000 in
private structure EvenDiagramLaws : Prop where
  identity_stack {a b : Nat} (f : H (a, b)) : (op.stack (op.identity a) f) = f
  stack_identity {a b : Nat} (f : H (a, b)) : (op.stack f (op.identity b)) = f
  stack_assoc {a b c d : Nat} (f : H (a, b)) (g : H (b, c)) (h : H (c, d)) :
    (op.stack (op.stack f g) h) = (op.stack f (op.stack g h))
  tensor_identity_identity (a b : Nat) : (without_expected_type (op.tensor (op.identity a) (op.identity b))) = (op.identity) (a + b)
  identity_tensor {a b : Nat} (f : H (a, b)) :
    shift (Nat.zero_add a) (Nat.zero_add b) ((without_expected_type (op.tensor (op.identity 0) f))) = f
  tensor_identity {a b : Nat} (f : H (a, b)) : (without_expected_type (op.tensor f (op.identity 0))) = f
  tensor_assoc {a b c d e f : Nat} (x : H (a, b)) (y : H (c, d)) (z : H (e, f)) :
    shift (Nat.add_assoc a c e) (Nat.add_assoc b d f) ((without_expected_type (op.tensor (without_expected_type (op.tensor x y)) z))) =
      (without_expected_type (op.tensor x (without_expected_type (op.tensor y z))))
  snake_left : (op.stack (without_expected_type (op.tensor op.cup (op.identity 1))) (without_expected_type (op.tensor (op.identity 1) op.cap))) = (op.identity) 1
  snake_right : (op.stack (without_expected_type (op.tensor (op.identity 1) op.cup)) (without_expected_type (op.tensor op.cap (op.identity 1)))) = (op.identity) 1
  even_identity (n : Nat) : Even op ((op.identity) n)
  even_cup : Even op op.cup
  even_cap : Even op op.cap
  even_stack {a b c : Nat} {x : H (a, b)} {y : H (b, c)} :
    Even op x → Even op y → Even op ((op.stack x y))
  even_tensor {a b c d : Nat} {x : H (a, b)} {y : H (c, d)} :
    Even op x → Even op y → Even op ((without_expected_type (op.tensor x y)))
  interchange (a b c d e f : Nat) (x : H (a, b)) (y : H (b, c))
      (u : H (d, e)) (v : H (e, f)) :
    Even op x → Even op y → Even op u → Even op v →
    (op.stack (without_expected_type (op.tensor x u)) (without_expected_type (op.tensor y v))) = (without_expected_type (op.tensor (op.stack x y) (op.stack u v)))

variable (L : EvenDiagramLaws op)

set_option maxHeartbeats 2000000 in
private def bend (f : H (0, 2)) : H (1, 1) :=
  (op.stack (without_expected_type (op.tensor f (op.identity 1))) (without_expected_type (op.tensor (op.identity 1) op.cap)))

set_option maxHeartbeats 2000000 in
private def unbend (t : H (1, 1)) : H (0, 2) :=
  (op.stack op.cup (without_expected_type (op.tensor t (op.identity 1))))

set_option maxHeartbeats 2000000 in
include L in
private theorem unbend_bend (f : H (0, 2)) (hf : Even op f) :
    unbend op (bend op f) = f := by
  have i := L.even_identity
  have c := L.even_cup
  have e := L.even_cap
  have outer := L.interchange 1 3 1 1 1 1
    ((without_expected_type (op.tensor f (op.identity 1)))) ((without_expected_type (op.tensor (op.identity 1) op.cap))) ((op.identity) 1) ((op.identity) 1)
    (L.even_tensor hf (i 1)) (L.even_tensor (i 1) e) (i 1) (i 1)
  rw [L.stack_identity] at outer
  have left := L.interchange 0 0 2 0 2 2 ((op.identity) 0) f op.cup ((op.identity) 2) (i 0) hf c (i 2)
  have unit : (without_expected_type (op.tensor (op.identity 0) op.cup)) = op.cup := L.identity_tensor op.cup
  rw [unit, L.identity_stack, L.stack_identity] at left
  have right := L.interchange 0 2 2 0 0 2 f ((op.identity) 2) ((op.identity) 0) op.cup hf (i 2) (i 0) c
  rw [L.tensor_identity, L.stack_identity, L.identity_stack] at right
  have assoc₁ : (without_expected_type (op.tensor (without_expected_type (op.tensor f (op.identity 1))) (op.identity 1))) = (without_expected_type (op.tensor f (without_expected_type (op.tensor (op.identity 1) (op.identity 1))))) :=
    L.tensor_assoc f ((op.identity) 1) ((op.identity) 1)
  have assoc₂ : (without_expected_type (op.tensor (without_expected_type (op.tensor (op.identity 1) op.cap)) (op.identity 1))) = (without_expected_type (op.tensor (op.identity 1) (without_expected_type (op.tensor op.cap (op.identity 1))))) :=
    L.tensor_assoc ((op.identity) 1) op.cap ((op.identity) 1)
  have assoc₃ : (without_expected_type (op.tensor (without_expected_type (op.tensor (op.identity 1) (op.identity 1))) op.cup)) = (without_expected_type (op.tensor (op.identity 1) (without_expected_type (op.tensor (op.identity 1) op.cup)))) :=
    L.tensor_assoc ((op.identity) 1) ((op.identity) 1) op.cup
  rw [L.tensor_identity_identity] at assoc₃
  have inner := L.interchange 1 1 1 1 3 1 ((op.identity) 1) ((op.identity) 1) ((without_expected_type (op.tensor (op.identity 1) op.cup))) ((without_expected_type (op.tensor op.cap (op.identity 1))))
    (i 1) (i 1) (L.even_tensor (i 1) c) (L.even_tensor e (i 1))
  rw [L.stack_identity, L.snake_right, L.tensor_identity_identity] at inner
  unfold unbend bend
  rw [← outer, assoc₁, L.tensor_identity_identity, assoc₂, ← L.stack_assoc,
    left, ← right, assoc₃, L.stack_assoc, inner, L.stack_identity]

set_option maxHeartbeats 2000000 in
include L in
private theorem bend_after_cup (s : H (2, 2)) (hs : Even op s) :
    bend op ((op.stack op.cup s)) = (op.stack (without_expected_type (op.tensor op.cup (op.identity 1))) (op.stack (without_expected_type (op.tensor s (op.identity 1))) (without_expected_type (op.tensor (op.identity 1) op.cap)))) := by
  have h := L.interchange 0 2 2 1 1 1 op.cup s ((op.identity) 1) ((op.identity) 1)
    L.even_cup hs (L.even_identity 1) (L.even_identity 1)
  rw [L.stack_identity] at h
  unfold bend
  rw [← h, L.stack_assoc]

set_option maxHeartbeats 2000000 in
include L in
private theorem bend_unbend (t : H (1, 1)) (ht : Even op t) :
    bend op (unbend op t) = t := by
  have i := L.even_identity
  have e := L.even_cap
  have assoc : (without_expected_type (op.tensor (without_expected_type (op.tensor t (op.identity 1))) (op.identity 1))) = (without_expected_type (op.tensor t (without_expected_type (op.tensor (op.identity 1) (op.identity 1))))) :=
    L.tensor_assoc t ((op.identity) 1) ((op.identity) 1)
  have first := L.interchange 1 1 1 2 2 0 t ((op.identity) 1) ((op.identity) 2) op.cap ht (i 1) (i 2) e
  rw [L.stack_identity, L.identity_stack] at first
  have second := L.interchange 1 1 1 2 0 0 ((op.identity) 1) t op.cap ((op.identity) 0) (i 1) ht e (i 0)
  rw [L.identity_stack, L.stack_identity, L.tensor_identity] at second
  unfold unbend
  rw [bend_after_cup op L _ (L.even_tensor ht (i 1)), assoc, L.tensor_identity_identity,
    first, ← second, ← L.stack_assoc, L.snake_left, L.identity_stack]

set_option maxHeartbeats 2000000 in
include L in
private theorem bend_right_token (t s : H (1, 1)) (ht : Even op t) (hs : Even op s)
    (hcap : (op.stack (without_expected_type (op.tensor s (op.identity 1))) op.cap) = (op.stack (without_expected_type (op.tensor (op.identity 1) t)) op.cap)) :
    bend op ((op.stack op.cup (without_expected_type (op.tensor (op.identity 1) s)))) = t := by
  have i := L.even_identity
  have c := L.even_cup
  have e := L.even_cap
  have assoc₁ : (without_expected_type (op.tensor (without_expected_type (op.tensor (op.identity 1) s)) (op.identity 1))) = (without_expected_type (op.tensor (op.identity 1) (without_expected_type (op.tensor s (op.identity 1))))) :=
    L.tensor_assoc ((op.identity) 1) s ((op.identity) 1)
  have assoc₂ : (without_expected_type (op.tensor (without_expected_type (op.tensor (op.identity 1) (op.identity 1))) t)) = (without_expected_type (op.tensor (op.identity 1) (without_expected_type (op.tensor (op.identity 1) t)))) :=
    L.tensor_assoc ((op.identity) 1) ((op.identity) 1) t
  have first := L.interchange 1 1 1 2 2 0 ((op.identity) 1) ((op.identity) 1) ((without_expected_type (op.tensor s (op.identity 1)))) op.cap
    (i 1) (i 1) (L.even_tensor hs (i 1)) e
  rw [L.stack_identity, hcap] at first
  have second := L.interchange 1 1 1 2 2 0 ((op.identity) 1) ((op.identity) 1) ((without_expected_type (op.tensor (op.identity 1) t))) op.cap
    (i 1) (i 1) (L.even_tensor (i 1) ht) e
  rw [L.stack_identity] at second
  have third := L.interchange 0 2 2 1 1 1 op.cup ((op.identity) 2) ((op.identity) 1) t c (i 2) (i 1) ht
  rw [L.stack_identity, L.identity_stack] at third
  have fourth := L.interchange 0 0 2 1 1 1 ((op.identity) 0) op.cup t ((op.identity) 1) (i 0) c ht (i 1)
  have unit : (without_expected_type (op.tensor (op.identity 0) t)) = t := L.identity_tensor t
  rw [unit, L.identity_stack, L.stack_identity] at fourth
  rw [bend_after_cup op L _ (L.even_tensor (i 1) hs), assoc₁, first, ← second,
    ← assoc₂, L.tensor_identity_identity, ← L.stack_assoc, third, ← fourth,
    L.stack_assoc, L.snake_left, L.stack_identity]

set_option maxHeartbeats 2000000 in
include L in
/-- The checked prototype uses a right mate equivalence. Here its two inverse
bends are written with the reviewed presentation's chronological operations
and only even instances of the source superinterchange relation. -/
private theorem cup_slide (t s : H (1, 1)) (ht : Even op t) (hs : Even op s)
    (hcap : (op.stack (without_expected_type (op.tensor s (op.identity 1))) op.cap) = (op.stack (without_expected_type (op.tensor (op.identity 1) t)) op.cap)) :
    (op.stack op.cup (without_expected_type (op.tensor t (op.identity 1)))) = (op.stack op.cup (without_expected_type (op.tensor (op.identity 1) s))) := by
  have h : bend op (unbend op t) = bend op ((op.stack op.cup (without_expected_type (op.tensor (op.identity 1) s)))) :=
    (bend_unbend op L t ht).trans (bend_right_token op L t s ht hs hcap).symm
  have left : Even op (unbend op t) :=
    L.even_stack L.even_cup (L.even_tensor ht (L.even_identity 1))
  have right := L.even_stack L.even_cup (L.even_tensor (L.even_identity 1) hs)
  have eq := congrArg (unbend op) h
  rw [unbend_bend op L _ left, unbend_bend op L _ right] at eq
  exact eq

end

set_option maxHeartbeats 2000000 in
private theorem member_of_rule {B Arg : Type*} {T : B → Type*}
    {rules : List (Set (Σ b : B, T b × T b))}
    {i : Nat} {family : Arg → Σ b : B, T b × T b}
    (h : rules[i]? = some (Set.range family)) (arg : Arg) :
    family arg ∈ {e | ∃ rule ∈ rules, e ∈ rule} :=
  ⟨Set.range family, List.mem_of_getElem? h, ⟨arg, rfl⟩⟩

set_option maxHeartbeats 2000000 in
private theorem even_component (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (h : F.1 1 = ⊥) :
    F.1 0 = ⊤ := by
  obtain ⟨_, _, internal, _, _, _, _, _, _, _, _⟩ := F.2.2.2
  apply top_unique
  rw [← internal.submodule_iSup_eq_top]
  apply iSup_le
  intro p
  have val := ZMod.val_lt p
  have eq : p.val = 0 ∨ p.val = 1 := by omega
  rcases eq with hp | hp
  · have hp' : p = 0 := by
      rw [← ZMod.natCast_zmod_val p, hp, Nat.cast_zero]
    rw [hp']
  · have hp' : p = 1 := by
      rw [← ZMod.natCast_zmod_val p, hp, Nat.cast_one]
    rw [hp', h]
    exact bot_le

set_option maxHeartbeats 2000000 in
private def equation {T : (Nat × Nat) → Type*} {b : Nat × Nat} (f g : T b) :
    Σ b : Nat × Nat, T b × T b := ⟨b, f, g⟩

set_option maxHeartbeats 2000000 in
private structure SourceFamilies {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {Raw : (Nat × Nat) → Type*} (grading : ZMod 2 → Submodule K A) (star : A → A)
    (raw : DiagramOperations K A Raw) (rules : List (Set (Σ b : Nat × Nat, Raw b × Raw b))) :
    Prop where
  ruleAddZero : rules[2]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨b, f⟩ => equation (raw.add f (raw.zero b))
          f))
  ruleOneScale : rules[4]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨_b, f⟩ => equation (raw.scale 1 f)
          f))
  ruleScaleZero : rules[6]? = some (Set.range (fun (args : K × (Σ b : (Nat × Nat), Raw b)) =>
      match args with
      | ⟨k, ⟨b, _f⟩⟩ => equation (raw.scale k (raw.zero b))
          (raw.zero b)))
  ruleIdentityStack : rules[14]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨a, _b⟩, f⟩ => equation (raw.stack (raw.identity a) f)
          f))
  ruleStackIdentity : rules[15]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨_a, b⟩, f⟩ => equation (raw.stack f (raw.identity b))
          f))
  ruleStackAssoc : rules[16]? = some (Set.range (fun (args : Σ a b c d : Nat, Raw (a, b) × Raw (b, c) × Raw (c, d)) =>
      match args with
      | ⟨_a, _b, _c, _d, f, g, h⟩ => equation (raw.stack (raw.stack f g) h)
          (raw.stack f (raw.stack g h))))
  ruleTensorIdentityIdentity : rules[17]? = some (Set.range (fun (args : Nat × Nat) =>
      match args with
      | ⟨a, b⟩ => equation (raw.tensor (raw.identity a) (raw.identity b))
          (raw.identity (a + b))))
  ruleIdentityTensor : rules[18]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨a, b⟩, f⟩ => equation (shift (Nat.zero_add a) (Nat.zero_add b) (raw.tensor (raw.identity 0) f))
          f))
  ruleTensorIdentity : rules[19]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨_a, _b⟩, f⟩ => equation (raw.tensor f (raw.identity 0))
          f))
  ruleTensorAssoc : rules[20]? = some (Set.range (fun (args : Σ a b c d e f : Nat, Raw (a, b) × Raw (c, d) × Raw (e, f)) =>
      match args with
      | ⟨a, b, c, d, e, f, x, y, z⟩ => equation (shift (Nat.add_assoc a c e) (Nat.add_assoc b d f) (raw.tensor (raw.tensor x y) z))
          (raw.tensor x (raw.tensor y z))))
  ruleOddStackParts : rules[27]? = some (Set.range (fun (args : Σ a b c : Nat, Bool × Bool × Raw (a, b) × Raw (b, c)) =>
      match args with
      | ⟨a, _b, c, p, q, f, g⟩ => equation (raw.odd (raw.stack (raw.part p f) (raw.part q g)))
          (if Bool.xor p q then (raw.stack (raw.part p f) (raw.part q g)) else (raw.zero (a, c)))))
  ruleOddTensorParts : rules[34]? = some (Set.range (fun (args : Σ a b c d : Nat, Bool × Bool × Raw (a, b) × Raw (c, d)) =>
      match args with
      | ⟨a, b, c, d, p, q, f, g⟩ => equation (raw.odd (raw.tensor (raw.part p f) (raw.part q g)))
          (if Bool.xor p q then (raw.tensor (raw.part p f) (raw.part q g)) else (raw.zero (a + c, b + d)))))
  ruleOddIdentity : rules[35]? = some (Set.range (fun (args : Nat) =>
      match args with
      | n => equation (raw.odd (raw.identity n))
          (raw.zero (n, n))))
  ruleSuperinterchange : rules[36]? = some (Set.range (fun (args : Σ a b c d e f : Nat, Bool × Bool × Bool × Bool × Raw (a, b) × Raw (b, c) × Raw (d, e) × Raw (e, f)) =>
      match args with
      | ⟨_a, _b, _c, _d, _e, _f, p, q, r, s, x, y, z, w⟩ => equation (raw.stack (raw.tensor (raw.part p x) (raw.part r z)) (raw.tensor (raw.part q y) (raw.part s w)))
          (raw.scale (if p && s then -1 else 1) (raw.tensor (raw.stack (raw.part p x) (raw.part q y)) (raw.stack (raw.part r z) (raw.part s w))))))
  ruleOddCup : rules[37]? = some (Set.range (fun (args : Unit) =>
      match args with
      | _ => equation (raw.odd (raw.cup))
          (raw.zero (0, 2))))
  ruleOddCap : rules[38]? = some (Set.range (fun (args : Unit) =>
      match args with
      | _ => equation (raw.odd (raw.cap))
          (raw.zero (2, 0))))
  ruleOddDot : rules[40]? = some (Set.range (fun (args : Unit) =>
      match args with
      | _ => equation (raw.odd (raw.dot))
          (raw.zero (1, 1))))
  ruleOddToken : rules[41]? = some (Set.range (fun (args : Σ p : ZMod 2, ↥(grading p)) =>
      match args with
      | ⟨p, a⟩ => equation (raw.odd (raw.token a.1))
          (if p = 1 then (raw.token a.1) else (raw.zero (1, 1)))))
  ruleSnakeLeft : rules[44]? = some (Set.range (fun (args : Unit) =>
      match args with
      | _ => equation (raw.stack (a := 1) (b := 3) (c := 1) (raw.tensor (a := 0) (b := 2) (c := 1) (d := 1) (raw.cup) (raw.identity 1)) (raw.tensor (a := 1) (b := 1) (c := 2) (d := 0) (raw.identity 1) (raw.cap)))
          (raw.identity 1)))
  ruleSnakeRight : rules[45]? = some (Set.range (fun (args : Unit) =>
      match args with
      | _ => equation (raw.stack (a := 1) (b := 3) (c := 1) (raw.tensor (a := 1) (b := 1) (c := 0) (d := 2) (raw.identity 1) (raw.cup)) (raw.tensor (a := 2) (b := 0) (c := 1) (d := 1) (raw.cap) (raw.identity 1)))
          (raw.identity 1)))
  ruleTokenOne : rules[48]? = some (Set.range (fun (args : Unit) =>
      match args with
      | _ => equation (raw.token 1)
          (raw.identity 1)))
  ruleTokenLinear : rules[49]? = some (Set.range (fun (args : K × K × A × A) =>
      match args with
      | ⟨k, l, a, b⟩ => equation (raw.token (k • a + l • b))
          (raw.add (raw.scale k (raw.token a)) (raw.scale l (raw.token b)))))
  ruleTokenMul : rules[50]? = some (Set.range (fun (args : A × A) =>
      match args with
      | ⟨a, b⟩ => equation (raw.stack (a := 1) (b := 1) (c := 1) (raw.token b) (raw.token a))
          (raw.token (a * b))))
  ruleTokenCap : rules[52]? = some (Set.range (fun (args : A) =>
      match args with
      | a => equation (raw.stack (a := 2) (b := 2) (c := 0) (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.token a) (raw.identity 1)) (raw.cap))
          (raw.stack (a := 2) (b := 2) (c := 0) (raw.tensor (a := 1) (b := 1) (c := 1) (d := 1) (raw.identity 1) (raw.token (star a))) (raw.cap))))
  ruleDotToken : rules[55]? = some (Set.range (fun (args : A) =>
      match args with
      | a => equation (raw.stack (a := 1) (b := 1) (c := 1) (raw.dot) (raw.token a))
          (raw.stack (a := 1) (b := 1) (c := 1) (raw.token a) (raw.dot))))

set_option maxHeartbeats 2000000 in
private def ClosureRelations {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {Hom : (Nat × Nat) → Type*} (star : A → A) (hom : DiagramOperations K A Hom) : Prop :=
  let dotPower (n : Nat) : Hom (1, 1) :=
    Nat.rec (hom.identity 1) (fun _ previous => hom.stack previous hom.dot) n
  let diagramClosure (n : Nat) (a : A) : Hom (0, 0) :=
    hom.stack (hom.stack hom.cup (hom.tensor (hom.identity 1) (hom.stack (hom.token a) (dotPower n)))) hom.cap
  (∀ (k l : K) (a b : A), hom.token (k • a + l • b) = hom.add (hom.scale k (hom.token a)) (hom.scale l (hom.token b))) ∧
  hom.token 1 = hom.identity 1 ∧
  (∀ a b : A, hom.stack (hom.token b) (hom.token a) = hom.token (a * b)) ∧
  (∀ a : A, hom.stack (hom.tensor (hom.token a) (hom.identity 1)) hom.cap =
    hom.stack (hom.tensor (hom.identity 1) (hom.token (star a))) hom.cap) ∧
  (∀ a : A, hom.stack hom.cup (hom.tensor (hom.token a) (hom.identity 1)) =
    hom.stack hom.cup (hom.tensor (hom.identity 1) (hom.token (star a)))) ∧
  (∀ a : A, hom.stack (hom.token a) hom.dot = hom.stack hom.dot (hom.token a)) ∧
  (∀ n : Nat, hom.odd (hom.identity n) = hom.zero (n, n)) ∧
  hom.odd hom.cup = hom.zero (0, 2) ∧ hom.odd hom.cap = hom.zero (2, 0) ∧ hom.odd hom.dot = hom.zero (1, 1) ∧
  (∀ a : A, hom.odd (hom.token a) = hom.zero (1, 1)) ∧
  (∀ n : Nat, hom.odd (dotPower n) = hom.zero (1, 1)) ∧
  (∀ (n : Nat) (a : A), hom.odd (diagramClosure n a) = hom.zero (0, 0)) ∧
  (∀ (a b c d e f : Nat) (x : Hom (a, b)) (y : Hom (b, c))
    (u : Hom (d, e)) (v : Hom (e, f)),
    hom.odd x = hom.zero (a, b) → hom.odd y = hom.zero (b, c) →
    hom.odd u = hom.zero (d, e) → hom.odd v = hom.zero (e, f) →
    hom.stack (hom.tensor x u) (hom.tensor y v) = hom.tensor (hom.stack x y) (hom.stack u v))

set_option maxHeartbeats 2000000 in
private theorem sourceRelations_of_families {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {Raw Hom : (Nat × Nat) → Type*}
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (purelyEven : F.1 1 = ⊥)
    {raw : DiagramOperations K A Raw} {hom : DiagramOperations K A Hom}
    {diagram : ∀ {b}, Raw b → Hom b} {rules : List (Set (Σ b : Nat × Nat, Raw b × Raw b))}
    (P : RuleProjection raw hom diagram {e | ∃ family ∈ rules, e ∈ family})
    (checks : SourceFamilies F.1 F.2.2.1 raw rules) :
    ClosureRelations F.2.2.1 hom := by
  let grading := F.1
  let star := F.2.2.1
  unfold ClosureRelations
  intro dotPower diagramClosure
  -- Pure evenness and the grading direct sum put every label in degree zero.
  have evenToken (a : A) : Even hom (hom.token a) := by
    have ha : a ∈ grading 0 := by
      change a ∈ F.1 0
      rw [even_component K A F purelyEven]
      exact Submodule.mem_top
    simpa only [Even, if_neg (show (0 : ZMod 2) ≠ 1 by decide)] using
      P.odd_token 0 a (member_of_rule checks.ruleOddToken ⟨0, ⟨a, ha⟩⟩)
  have evenPart {b : Nat × Nat} {f : Hom b} (hf : Even hom f) : hom.part false f = f := by
    change hom.add f (hom.scale (-1) (hom.odd f)) = f
    have h₀ : hom.scale (-1) (hom.zero b) = hom.zero b :=
      P.scale_zero (-1) b (member_of_rule checks.ruleScaleZero (-1, ⟨b, raw.zero b⟩))
    rw [show hom.odd f = hom.zero b from hf, h₀]
    exact P.add_zero b (fun x => member_of_rule checks.ruleAddZero ⟨b, x⟩) f
  have L : EvenDiagramLaws hom := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b x
      exact P.identity_stack a b (fun f => member_of_rule checks.ruleIdentityStack ⟨(a, b), f⟩) x
    · intro a b x
      exact P.stack_identity a b (fun f => member_of_rule checks.ruleStackIdentity ⟨(a, b), f⟩) x
    · intro a b c d x y z
      exact P.stack_assoc a b c d
        (fun f g h => member_of_rule checks.ruleStackAssoc ⟨a, b, c, d, f, g, h⟩) x y z
    · intro a b
      exact P.tensor_identity_identity a b (member_of_rule checks.ruleTensorIdentityIdentity (a, b))
    · intro a b x
      exact P.identity_tensor a b (fun f => member_of_rule checks.ruleIdentityTensor ⟨(a, b), f⟩) x
    · intro a b x
      exact P.tensor_identity a b (fun f => member_of_rule checks.ruleTensorIdentity ⟨(a, b), f⟩) x
    · intro a b c d e f x y z
      exact P.tensor_assoc a b c d e f
        (fun u v w => member_of_rule checks.ruleTensorAssoc ⟨a, b, c, d, e, f, u, v, w⟩) x y z
    · exact P.snake_left (member_of_rule checks.ruleSnakeLeft ())
    · exact P.snake_right (member_of_rule checks.ruleSnakeRight ())
    · intro n
      exact P.odd_identity n (member_of_rule checks.ruleOddIdentity n)
    · exact P.odd_cup (member_of_rule checks.ruleOddCup ())
    · exact P.odd_cap (member_of_rule checks.ruleOddCap ())
    · intro a b c x y hx hy
      have h := P.odd_stack_parts a b c false false
        (fun f g => member_of_rule checks.ruleOddStackParts ⟨a, b, c, false, false, f, g⟩) x y
      rw [evenPart hx, evenPart hy] at h
      exact h
    · intro a b c d x y hx hy
      have h := P.odd_tensor_parts a b c d false false
        (fun f g => member_of_rule checks.ruleOddTensorParts ⟨a, b, c, d, false, false, f, g⟩) x y
      rw [evenPart hx, evenPart hy] at h
      exact h
    · intro a b c d e f x y u v hx hy hu hv
      have h := P.superinterchange a b c d e f false false false false
        (fun x y u v => member_of_rule checks.ruleSuperinterchange
          ⟨a, b, c, d, e, f, false, false, false, false, x, y, u, v⟩) x y u v
      rw [evenPart hx, evenPart hy, evenPart hu, evenPart hv] at h
      exact h.trans (P.one_scale (a + d, c + f)
        (fun t => member_of_rule checks.ruleOneScale ⟨(a + d, c + f), t⟩) _)
  have capSlide (a : A) :
      hom.stack (hom.tensor (hom.token a) (hom.identity 1)) hom.cap =
      hom.stack (hom.tensor (hom.identity 1) (hom.token (star a))) hom.cap :=
    P.token_cap star a (member_of_rule checks.ruleTokenCap a)
  have cupSlide (a : A) :
      hom.stack hom.cup (hom.tensor (hom.token a) (hom.identity 1)) =
      hom.stack hom.cup (hom.tensor (hom.identity 1) (hom.token (star a))) := by
    obtain ⟨_, _, _, _, _, _, _, _, involutive, _, _⟩ := F.2.2.2
    have h := capSlide (star a)
    have hstar : star (star a) = a := involutive a
    rw [hstar] at h
    exact cup_slide hom L (hom.token a) (hom.token (star a)) (evenToken a) (evenToken (star a)) h
  have evenDot : Even hom hom.dot := P.odd_dot (member_of_rule checks.ruleOddDot ())
  have evenPower (n : Nat) : Even hom (dotPower n) := by
    induction n with
    | zero => exact L.even_identity 1
    | succ n ih => exact L.even_stack ih evenDot
  have evenClosure (n : Nat) (a : A) : Even hom (diagramClosure n a) :=
    L.even_stack (L.even_stack L.even_cup
      (L.even_tensor (L.even_identity 1) (L.even_stack (evenToken a) (evenPower n))))
      L.even_cap
  exact ⟨fun k l a b => P.token_linear k l a b (member_of_rule checks.ruleTokenLinear (k, l, a, b)),
    P.token_one (member_of_rule checks.ruleTokenOne ()),
    fun a b => P.token_mul a b (member_of_rule checks.ruleTokenMul (a, b)),
    capSlide, cupSlide, fun a => (P.dot_token a (member_of_rule checks.ruleDotToken a)).symm,
    L.even_identity, L.even_cup, L.even_cap, evenDot, evenToken, evenPower, evenClosure,
    L.interchange⟩


set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
/-- Connect the registered quotient descent, relation validity and
surjectivity certificates to the operations of §2, equation (4).
The indexed families are checked in the presentation at the call site. -/
private theorem sourceRelations_from_certificates :
∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A]
  (F : _root_.SymmetricInvolutiveFrobeniusData K A)
  (_purelyEven : F.1 1 = ⊥),
  let grading := F.1
  let star := F.2.2.1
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
    SourceFamilies grading star raw rules →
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
  ClosureRelations star hom := by
  intro K A _ _ _ F purelyEven grading star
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
  exact sourceRelations_of_families F purelyEven P checks

end RightTokenClosure

set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
/-- The exact missing obligation in the reviewed right-token closure.
Equation (4) stacks its right-leg token below the dot power. The token
and cap equations come from (3.2), dot commutation from (3.12), and the
cup equation (Lemma 3.2, (3.4)) follows by bending with the two (3.1) snakes. -/
theorem RightTokenClosure_sourceRelations :
∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A]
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
  (∀ (n : Nat) (a : A), odd (diagramClosure n a) = zero (0, 0)) ∧
  (∀ (a b c d e f : Nat) (x : Hom (a, b)) (y : Hom (b, c))
    (u : Hom (d, e)) (v : Hom (e, f)),
    odd x = zero (a, b) → odd y = zero (b, c) →
    odd u = zero (d, e) → odd v = zero (e, f) →
    stack (tensor x u) (tensor y v) = tensor (stack x y) (stack u v)) := by
  intro K A _ _ _ F purelyEven presentation apply zero Hom identity cup cap dot token
  intro add scale odd stack tensor dotPower diagramClosure
  exact RightTokenClosure.sourceRelations_from_certificates K A F purelyEven
    (Hom := Hom) (diagram := fun {_} t => Quotient.mk _ t) apply
    presentation.2.down.1 presentation.2.down.2.1 presentation.2.down.2.2.2.1
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
noncomputable def RightTokenClosure : (
∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A]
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
        stack (tensor x u) (tensor y v) = tensor (stack x y) (stack u v)) }
) :=
(fun K A _ _ _ F purelyEven => by
  intro presentation apply zero Hom identity cup cap dot token add scale odd stack tensor dotPower diagramClosure
  refine ⟨diagramClosure, fun _ _ => rfl, ?_⟩
  exact (show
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
      (∀ (n : Nat) (a : A), odd (diagramClosure n a) = zero (0, 0)) ∧
      (∀ (a b c d e f : Nat) (x : Hom (a, b)) (y : Hom (b, c))
        (u : Hom (d, e)) (v : Hom (e, f)),
        odd x = zero (a, b) → odd y = zero (b, c) →
        odd u = zero (d, e) → odd v = zero (e, f) →
        stack (tensor x u) (tensor y v) = tensor (stack x y) (stack u v)) from
    _root_.RightTokenClosure_sourceRelations K A F purelyEven))

run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"RCA_PHASE after_RightTokenClosure_declarations {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  let axioms ← Lean.collectAxioms `RightTokenClosure
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for RightTokenClosure: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"RCA_AXIOMS RightTokenClosure {axioms}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"RCA_PHASE after_RightTokenClosure_AX {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"RCA_PHASE before_CyclicTokenClosure {(← IO.monoMsNow)}"
    (← IO.getStderr).flush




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

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
private abbrev dotPower {K A : Type*} {H : (Nat × Nat) → Type*}
    (op : DiagramOperations K A H) (n : Nat) : H (1, 1) :=
  Nat.rec (op.identity 1) (fun _ previous => op.stack previous op.dot) n

set_option maxHeartbeats 2000000 in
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


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"RCA_PHASE cyclic_before_abstract_cyclicity {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
private def equation {T : (Nat × Nat) → Type*} {b : Nat × Nat} (f g : T b) :
    Σ b : Nat × Nat, T b × T b := ⟨b, f, g⟩

set_option maxHeartbeats 2000000 in
private theorem member_of_rule {B Arg : Type*} {T : B → Type*}
    {rules : List (Set (Σ b : B, T b × T b))}
    {i : Nat} {family : Arg → Σ b : B, T b × T b}
    (h : rules[i]? = some (Set.range family)) (arg : Arg) :
    family arg ∈ {e | ∃ rule ∈ rules, e ∈ rule} :=
  ⟨Set.range family, List.mem_of_getElem? h, ⟨arg, rfl⟩⟩

-- The numbered families here are the existing vector space, strict category,
-- bilinearity and grading equations of AffineFrobeniusBrauerPresentation.
set_option maxHeartbeats 2000000 in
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

set_option maxHeartbeats 2000000 in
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


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"RCA_PHASE cyclic_before_native_operations {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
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



run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"RCA_PHASE cyclic_before_native_laws {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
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


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"RCA_PHASE cyclic_before_public_theorem {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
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
  have laws : CyclicTokenClosure.DiagramLaws op := CyclicTokenClosure.nativeLaws K A F
  have relations := (_root_.RightTokenClosure K A F purelyEven).2
  have starStar : Function.Involutive (fun a : A => F.2.2.1 a) :=
    F.2.2.2.2.2.2.2.2.2.2.2.1
  have checked := CyclicTokenClosure.of_relations op laws (fun a => F.2.2.1 a) starStar β
    relations.1 relations.2.1 relations.2.2.2.1 relations.2.2.2.2.1
    relations.2.2.2.2.2.1 relations.2.2.2.2.2.2.1 (relations.2.2.2.2.2.2.2.1 1)
    relations.2.2.2.2.2.2.2.2.2.2.2.1 relations.2.2.2.2.2.2.2.2.2.2.2.2.1
    (relations.2.2.2.2.2.2.2.2.2.2.2.2.2.2 1 1 1 1 1 1)
  exact checked)

run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"RCA_PHASE after_CyclicTokenClosure_declarations {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  let axioms ← Lean.collectAxioms `CyclicTokenClosure
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for CyclicTokenClosure: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"RCA_AXIOMS CyclicTokenClosure {axioms}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"RCA_PHASE after_CyclicTokenClosure_AX {(← IO.monoMsNow)}"
    (← IO.getStderr).flush



run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_PHASE before_declarations {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

namespace ThroughStringWitness

-- Checked evaluator from GenericRendererOnly.lean at revision
-- ff8d2a8894fd84dfb20c5e7eb387901a3252042f (Apache-2.0).
-- Its symbolic Hom keeps the presented operations abstract during list
-- recursion. In the empty upper word, identity_transport identifies the
-- identity after the boundary-length cast. The singleton multiset retains
-- its unique bubble even with the source renderer's chosen order.

run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_genericSourceThroughRenderer {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
private theorem genericSourceThroughRenderer :
∀ (K : Type*) (A : Type*) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
  (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type*),
  let Eigenspace (eigenvalue : K) : _root_.Submodule K A :=
    _root_.Module.End.eigenspace F.2.2.1 eigenvalue
  ∀ (BPlus : _root_.Module.Basis JPlus K (Eigenspace 1))
    (BMinus : _root_.Module.Basis JMinus K (Eigenspace (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (BPlus i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (BMinus i : A) ∈ F.1 p),
  let r : _root_.Nat := 1
  let s : _root_.Nat := 1
  let Endpoint := _root_.Fin (r + s)
  let Matching := {p : _root_.Equiv.Perm Endpoint //
    _root_.Function.Involutive p ∧ ∀ i : Endpoint, p i ≠ i}
  let StringOf (m : Matching) := {i : Endpoint // i < m.1 i}
  let component (m : Matching) (i : Endpoint) : StringOf m :=
    ⟨_root_.Min.min i (m.1 i), by
      rcases _root_.lt_or_gt_of_ne (_root_.Ne.symm (m.2.2 i)) with h | h
      · rw [_root_.min_eq_left (_root_.le_of_lt h)]
        exact h
      · rw [_root_.min_eq_right (_root_.le_of_lt h), m.2.1 i]
        exact h⟩
  let bottom (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange r).map (fun i => (component m (_root_.Fin.castAdd s i)).1)
  let top (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange s).map (fun i => (component m (_root_.Fin.natAdd r i)).1)
  -- A horizontal cut records the component of each wire, in left-to-right order.
  -- A tile swaps adjacent wires, caps adjacent wires, or creates a cup.
  let Move := (Endpoint × Endpoint) ⊕ Endpoint ⊕ Endpoint
  let Tile := _root_.List Endpoint × _root_.List Endpoint × Move
  let inputWires : Move → _root_.List Endpoint :=
    fun
    | .inl (a, b) => [a, b]
    | .inr (.inl a) => [a, a]
    | .inr (.inr _) => []
  let outputWires : Move → _root_.List Endpoint :=
    fun
    | .inl (a, b) => [b, a]
    | .inr (.inl _) => []
    | .inr (.inr a) => [a, a]
  let beforeTile (tile : Tile) : _root_.List Endpoint :=
    (tile.1 ++ inputWires tile.2.2) ++ tile.2.1
  let afterTile (tile : Tile) : _root_.List Endpoint :=
    (tile.1 ++ outputWires tile.2.2) ++ tile.2.1
  let connects (first last : _root_.List Endpoint) (word : _root_.List Tile) : Prop :=
    (_root_.List.rec (motive := fun _ => _root_.List Endpoint → Prop)
      (fun here => here = last)
      (fun tile _ rest here => here = beforeTile tile ∧ rest (afterTile tile)) word) first
  let bendOn (a : Endpoint) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl _ => _root_.False
    | .inr (.inl b) => b = a
    | .inr (.inr b) => b = a
  let crossingOf (a b : Endpoint) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl (x, y) => (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    | .inr _ => _root_.False
  let allowedTile (m : Matching) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl (a, b) => a ≠ b
    | .inr (.inl a) => a < m.1 a ∧ a.val < r ∧ (m.1 a).val < r
    | .inr (.inr a) => a < m.1 a ∧ r ≤ a.val ∧ r ≤ (m.1 a).val
  let NormalWord (m : Matching) (word : _root_.List Tile) : Prop :=
    (∀ tile ∈ word, allowedTile m tile) ∧
    (∀ a : Endpoint, (word.filter (fun tile =>
      @_root_.Decidable.decide (bendOn a tile) (_root_.Classical.propDecidable _))).length ≤ 1) ∧
    (∀ a b : Endpoint, (word.filter (fun tile =>
      @_root_.Decidable.decide (crossingOf a b tile) (_root_.Classical.propDecidable _))).length ≤ 1)
  let Label := JPlus ⊕ JMinus
  let labelValue : Label → A := fun
    | .inl i => BPlus i
    | .inr i => BMinus i
  let Mark := Label × _root_.Nat
  let Bubble := {mark : Mark //
    match mark.1 with
    | .inl _ => _root_.Even mark.2
    | .inr _ => _root_.Odd mark.2}
  let isCup (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inr _) => _root_.True
    | _ => _root_.False
  let isCap (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inl _) => _root_.True
    | _ => _root_.False
  -- Each cup-cap pair straddles the bubble row, in either vertical order.
  let InBand (lower upper : _root_.List Tile) : Prop :=
    ∀ cupTile ∈ lower ++ upper, ∀ capTile ∈ lower ++ upper,
      isCup cupTile → isCap capTile →
      (cupTile ∈ lower ∧ capTile ∈ upper) ∨ (cupTile ∈ upper ∧ capTile ∈ lower)
  let Representative (m : Matching) :=
    {word : _root_.List Tile //
      connects (bottom m) (top m) word ∧ NormalWord m word}
  let Cut (m : Matching) (rep : Representative m) :=
    Σ middle : _root_.List Endpoint,
      {halves : _root_.List Tile × _root_.List Tile //
        rep.1 = halves.1 ++ halves.2 ∧
        connects (bottom m) middle halves.1 ∧ connects middle (top m) halves.2}
  let Fits (m : Matching) (rep : Representative m) (cut : Cut m rep)
      (bubbles : _root_.List Bubble) : Prop :=
    bubbles ≠ [] → InBand cut.2.1.1 cut.2.1.2
  let Decorations (m : Matching) (rep : Representative m) :=
    Σ marks : StringOf m → Mark, Σ bubbles : _root_.List Bubble,
      {cut : Cut m rep // Fits m rep cut bubbles}
  let atCut (m : Matching) (rep : Representative m)
      (marks : StringOf m → Mark) (bubbles : _root_.List Bubble)
      (cut : Cut m rep) (fits : Fits m rep cut bubbles) : Decorations m rep :=
    ⟨marks, bubbles, cut, fits⟩
  let withoutBubbles (m : Matching) (rep : Representative m)
      (marks : StringOf m → Mark) : Decorations m rep :=
    let lastCut : Cut m rep :=
      ⟨top m, (rep.1, []), (_root_.List.append_nil rep.1).symm, rep.2.1, rfl⟩
    atCut m rep marks [] lastCut (fun h => _root_.False.elim (h rfl))
  let Diagram (representative : ∀ m : Matching, Representative m) :=
    Σ m : Matching, Decorations m (representative m)
  let renderIn {H : _root_.Nat × _root_.Nat → Type _}
      (identity : ∀ n : _root_.Nat, H (n, n))
      (cup : H (0, 2)) (cap : H (2, 0)) (cross : H (2, 2)) (dot : H (1, 1))
      (token : A → H (1, 1))
      (stack : ∀ {a b c : _root_.Nat}, H (a, b) → H (b, c) → H (a, c))
      (tensor : ∀ {a b c d : _root_.Nat}, H (a, b) → H (c, d) → H (a + c, b + d))
      (representative : ∀ m : Matching, Representative m)
      (d : Diagram representative) : H (r, s) :=
    let shift {a b c d : _root_.Nat} (h : a = c) (k : b = d) (f : H (a, b)) : H (c, d) :=
      _root_.Eq.mp (_root_.congrArg (fun n => H (n, d)) h)
        (_root_.Eq.mp (_root_.congrArg (fun n => H (a, n)) k) f)
    let frame {a b : _root_.Nat} (left right : _root_.List Endpoint) (f : H (a, b)) :
        H (left.length + a + right.length, left.length + b + right.length) :=
      tensor (tensor (identity left.length) f) (identity right.length)
    let width (left wires right : _root_.List Endpoint) :
        left.length + wires.length + right.length = ((left ++ wires) ++ right).length := by
      simp only [_root_.List.length_append]
    let drawTile (tile : Tile) : H ((beforeTile tile).length, (afterTile tile).length) :=
      match tile with
      | (left, right, .inl (a, b)) =>
        shift (width left [a, b] right) (width left [b, a] right) (frame left right cross)
      | (left, right, .inr (.inl a)) =>
        shift (width left [a, a] right) (width left [] right) (frame left right cap)
      | (left, right, .inr (.inr a)) =>
        shift (width left [] right) (width left [a, a] right) (frame left right cup)
    let drawWord (last : _root_.List Endpoint) (word : _root_.List Tile) :
        ∀ first : _root_.List Endpoint, connects first last word → H (first.length, last.length) :=
      _root_.List.rec (motive := fun word =>
        ∀ first : _root_.List Endpoint, connects first last word → H (first.length, last.length))
        (fun first h => shift (_root_.congrArg _root_.List.length h.symm) rfl (identity last.length))
        (fun tile _ drawRest first h =>
          stack (shift (_root_.congrArg _root_.List.length h.1.symm) rfl (drawTile tile))
            (drawRest (afterTile tile) h.2)) word
    let dotPower : _root_.Nat → H (1, 1) :=
      _root_.Nat.rec (identity 1) (fun _ power => stack power dot)
    let tokenWithDots (mark : Mark) : H (1, 1) :=
      stack (token (labelValue mark.1)) (dotPower mark.2)
    let row : ∀ n : _root_.Nat, (_root_.Fin n → H (1, 1)) → H (n, n) :=
      _root_.Nat.rec (fun _ => identity 0)
        (fun n preceding atPosition =>
          tensor (preceding (fun i => atPosition (_root_.Fin.castSucc i))) (atPosition (_root_.Fin.last n)))
    let bubbleMorphism (b : Bubble) : H (0, 0) :=
      stack (stack cup (tensor (identity 1) (tokenWithDots b.1))) cap
    let bubbleRow (bubbles : _root_.List Bubble) : H (0, 0) :=
      bubbles.foldr (fun b rest => tensor (bubbleMorphism b) rest) (identity 0)
    let m := d.1
    let marks := d.2.1
    -- Definition 4.3 permits a fixed order for each bubble chain.
    -- Multiset.toList chooses one list per permutation class, retaining multiplicities.
    let bubbles : _root_.List Bubble :=
      _root_.Multiset.toList (d.2.2.1 : _root_.Multiset Bubble)
    let cut := d.2.2.2.1
    let middle := cut.1
    let halves := cut.2
    let lowerMarks : H (r, r) := row r (fun i =>
      let j := _root_.Fin.castAdd s i
      let partner := m.1 j
      if r ≤ partner.val ∨ partner < j then tokenWithDots (marks (component m j))
      else identity 1)
    let upperMarks : H (s, s) := row s (fun i =>
      let j := _root_.Fin.natAdd r i
      let partner := m.1 j
      if r ≤ partner.val ∧ j < partner then tokenWithDots (marks (component m j))
      else identity 1)
    let lowerWord : H (r, middle.length) :=
      shift (by simp [bottom]) rfl (drawWord middle halves.1.1 (bottom m) halves.2.2.1)
    let upperWord : H (middle.length, s) :=
      shift rfl (by simp [top]) (drawWord (top m) halves.1.2 middle halves.2.2.2)
    stack (stack (stack (stack lowerMarks lowerWord)
      (tensor (identity middle.length) (bubbleRow bubbles))) upperWord) upperMarks
  ∀ (representative : ∀ m : Matching, Representative m) (m : Matching)
    (partnerBottom : m.1 0 = 1) (partnerTop : m.1 1 = 0)
    (emptyWord : (representative m).1 = [])
    (bottomEq : bottom m = [0]) (topEq : top m = [0])
    (iOne iA : JPlus) (evenZero : Even (0 : Nat)),
  let marks : StringOf m → Mark := fun _ => (.inl iOne, 0)
  let bubble : Bubble := ⟨(.inl iA, 0), evenZero⟩
  let cut : Cut m (representative m) :=
    ⟨[0], ([], []), emptyWord, bottomEq, topEq.symm⟩
  let fits : Fits m (representative m) cut [bubble] :=
    fun _ _ member => (List.not_mem_nil member).elim
  let d : Diagram representative := ⟨m, marks, [bubble], cut, fits⟩
  ∀ (H : Nat × Nat → Type*)
    (identity : ∀ n : Nat, H (n,n)) (cup : H (0,2)) (cap : H (2,0))
    (cross : H (2,2)) (dot : H (1,1)) (token : A → H (1,1))
    (stack : ∀ {a b c : Nat}, H (a,b) → H (b,c) → H (a,c))
    (tensor : ∀ {a b c d : Nat}, H (a,b) → H (c,d) → H (a+c,b+d)),
  let mark := stack (token (BPlus iOne : A)) (identity 1)
  let closure : H (0,0) :=
    stack (stack cup (tensor (identity 1)
      (stack (token (BPlus iA : A)) (identity 1)))) cap
  renderIn identity cup cap cross dot token (@stack) (@tensor) representative d =
    stack (stack (stack (stack (tensor (identity 0) mark) (identity 1))
      (tensor (identity 1) (tensor closure (identity 0)))) (identity 1))
      (tensor (identity 0) (identity 1))
 := by
  intro K A instField instRing instAlg F JPlus JMinus
  intro Eigenspace BPlus BMinus plusHomogeneous minusHomogeneous r s
  intro Endpoint Matching StringOf component bottom top Move Tile inputWires outputWires
  intro beforeTile afterTile connects bendOn crossingOf allowedTile NormalWord
  intro Label labelValue Mark Bubble isCup isCap InBand Representative Cut Fits
  intro Decorations atCut withoutBubbles Diagram renderIn
  intro representative m partnerBottom partnerTop emptyWord bottomEq topEq iOne iA evenZero
  intro marks bubble cut fits d H identity cup cap cross dot token stack tensor mark closure
  have identity_transport (n : Nat) (hn : n = 1)
      (h : H (n,n) = H (1,1)) : cast h (identity n) = identity 1 := by
    subst n
    rfl
  have topLength : (top m).length = 1 := congrArg List.length topEq
  have topIdentity (h : H ((top m).length, (top m).length) = H (1,1)) :
      cast h (identity (top m).length) = identity 1 :=
    identity_transport _ topLength h
  simp [renderIn, d, cut, marks, bubble, mark, closure, r, s, bottom, top,
    component, labelValue, partnerBottom, partnerTop, Multiset.coe_singleton,
    Multiset.toList_singleton, topIdentity]


run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.genericSourceThroughRenderer
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.genericSourceThroughRenderer: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_genericSourceThroughRenderer {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_Endpoint {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
abbrev Endpoint := Fin 2

run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.Endpoint
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.Endpoint: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_Endpoint {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_Matching {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
abbrev Matching := {p : Equiv.Perm Endpoint // Function.Involutive p ∧ ∀ i, p i ≠ i}


run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.Matching
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.Matching: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_Matching {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_partner_bottom {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
private theorem partner_bottom (m : Matching) : m.1 0 = 1 :=
  Fin.eq_one_of_ne_zero (m.1 0) (m.2.2 0)


run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.partner_bottom
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.partner_bottom: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_partner_bottom {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_partner_top {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
private theorem partner_top (m : Matching) : m.1 1 = 0 :=
  (congrArg m.1 (partner_bottom m).symm).trans (m.2.1 0)


run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.partner_top
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.partner_top: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_partner_top {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_through_match_involutive {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
private theorem through_match_involutive : Function.Involutive (Equiv.swap (0 : Endpoint) 1) := by
  intro i
  exact congrArg (fun p : Equiv.Perm Endpoint => p i) (Equiv.swap_swap 0 1)


run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.through_match_involutive
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.through_match_involutive: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_through_match_involutive {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_throughMatching {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
abbrev throughMatching : Matching :=
  ⟨Equiv.swap 0 1, through_match_involutive, by
    apply (Fin.forall_fin_two (p := fun i : Fin 2 => Equiv.swap 0 1 i ≠ i)).mpr
    constructor
    · rw [Equiv.swap_apply_left]; decide
    · rw [Equiv.swap_apply_right]; decide⟩

run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.throughMatching
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.throughMatching: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_throughMatching {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_StringOf {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
abbrev StringOf (m : Matching) := {i : Endpoint // i < m.1 i}

run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.StringOf
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.StringOf: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_StringOf {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_component {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
abbrev component (m : Matching) (i : Endpoint) : StringOf m :=
    ⟨_root_.Min.min i (m.1 i), by
      rcases _root_.lt_or_gt_of_ne (_root_.Ne.symm (m.2.2 i)) with h | h
      · rw [_root_.min_eq_left (_root_.le_of_lt h)]
        exact h
      · rw [_root_.min_eq_right (_root_.le_of_lt h), m.2.1 i]
        exact h⟩

run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.component
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.component: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_component {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_bottom {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
abbrev bottom (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange 1).map (fun i => (component m (_root_.Fin.castAdd 1 i)).1)

run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.bottom
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.bottom: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_bottom {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_top {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
abbrev top (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange 1).map (fun i => (component m (_root_.Fin.natAdd 1 i)).1)

-- A certified (1,1) representative necessarily draws the manuscript's
-- vertical strand. The two boundary lists name the same component.

run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.top
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.top: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_top {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_bottom_eq {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
private theorem bottom_eq (m : Matching) : bottom m = [0] := by
  change [min 0 (m.1 0)] = [0]
  rw [partner_bottom]
  rfl


run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.bottom_eq
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.bottom_eq: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_bottom_eq {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_top_eq {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
private theorem top_eq (m : Matching) : top m = [0] := by
  change [min 1 (m.1 1)] = [0]
  rw [partner_top]
  rfl


run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.top_eq
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.top_eq: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_top_eq {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_representativeFamilyType {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
def representativeFamilyType {I : Type} {Output : I → Type}
    (_constructor : (i : I) → Output i) : Type := I


run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.representativeFamilyType
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.representativeFamilyType: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_representativeFamilyType {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_completeThroughStringFamily {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
/-- Supply the complete family of vertical representatives to the native D constructor. -/
def completeThroughStringFamily
    (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (JPlus JMinus : Type)
    (positive : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
    (negative : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1)))
    (hPlus : ∀ i : JPlus, ∃ p : ZMod 2, (positive i : A) ∈ F.1 p)
    (hMinus : ∀ i : JMinus, ∃ p : ZMod 2, (negative i : A) ∈ F.1 p) :
    representativeFamilyType (_root_.DecoratedBrauerMatchingSet K A F JPlus JMinus
      positive negative hPlus hMinus 1 1) := by
  unfold representativeFamilyType
  intro m
  refine ⟨[], (bottom_eq m).trans (top_eq m).symm, ?_⟩
  refine ⟨?_, fun _ => Nat.zero_le 1, fun _ _ => Nat.zero_le 1⟩
  intro tile ht
  exact (List.not_mem_nil ht).elim


run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.completeThroughStringFamily
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.completeThroughStringFamily: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_completeThroughStringFamily {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_native_word_empty {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
private theorem native_word_empty
    (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (JPlus JMinus : Type)
    (positive : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
    (negative : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1)))
    (hPlus : ∀ i : JPlus, ∃ p : ZMod 2, (positive i : A) ∈ F.1 p)
    (hMinus : ∀ i : JMinus, ∃ p : ZMod 2, (negative i : A) ∈ F.1 p) :
    let constructD := _root_.DecoratedBrauerMatchingSet K A F JPlus JMinus
      positive negative hPlus hMinus 1 1
    ∀ (rep : representativeFamilyType constructD) (m : Matching), (rep m).1 = [] := by
  intro constructD rep m
  have wf := (rep m).2
  generalize (rep m).1 = word at wf ⊢
  cases word with
  | nil => rfl
  | cons tile rest =>
    exfalso
    have width := congrArg List.length wf.1.1
    have allowed := wf.2.1 tile List.mem_cons_self
    rcases tile with ⟨left, right, move⟩
    rcases move with ⟨a, b⟩ | (a | a)
    · change 1 = ((left ++ [a,b]) ++ right).length at width
      simp only [List.length_append, List.length_cons, List.length_nil] at width
      omega
    · change 1 = ((left ++ [a,a]) ++ right).length at width
      simp only [List.length_append, List.length_cons, List.length_nil] at width
      omega
    · change a < m.1 a ∧ 1 ≤ a.val ∧ 1 ≤ (m.1 a).val at allowed
      have ha : a.val < (m.1 a).val := allowed.1
      have hb := (m.1 a).isLt
      omega

end ThroughStringWitness
namespace ThroughStringWitness
open AffineFrobeniusBrauerPresentation


run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.native_word_empty
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.native_word_empty: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_native_word_empty {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_VerticalLaws {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
private structure VerticalLaws {K A : Type} {H : Nat × Nat → Type}
    (op : DiagramOperations K A H) : Prop where
  unit_stack (f : H (0, 0)) : op.stack (op.identity 0) f = f
  stack_identity (f : H (1, 1)) : op.stack f (op.identity 1) = f
  identity_tensor (f : H (1, 1)) : op.tensor (a := 0) (b := 0) (op.identity 0) f = f
  tensor_unit (f : H (0, 0)) : op.tensor (c := 0) (d := 0) f (op.identity 0) = f
  tensor_identity (f : H (1, 1)) : op.tensor (c := 0) (d := 0) f (op.identity 0) = f
  tensor_zero (f : H (1, 1)) : op.tensor (c := 0) (d := 0) f (op.zero (0, 0)) = op.zero (1, 1)


run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.VerticalLaws
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.VerticalLaws: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_VerticalLaws {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_equation {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
private def equation {T : (Nat × Nat) → Type*} {b : Nat × Nat} (f g : T b) :
    Σ b : Nat × Nat, T b × T b := ⟨b, f, g⟩


run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.equation
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.equation: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_equation {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_memberAt {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
private theorem memberAt {B Arg : Type*} {T : B → Type*}
    {rules : List (Set (Σ b : B, T b × T b))}
    {i : Nat} {family : Arg → Σ b : B, T b × T b}
    (h : rules[i]? = some (Set.range family)) (arg : Arg) :
    family arg ∈ {e | ∃ rule ∈ rules, e ∈ rule} := by
  obtain ⟨hi, hIndex⟩ := List.getElem?_eq_some_iff.mp h
  exact RuleProjection.mem_rule rules i hi family hIndex arg

-- Only the four unit laws and right tensor-zero are needed for steps 2–3.

run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.memberAt
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.memberAt: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_memberAt {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_VerticalFamilies {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
private structure VerticalFamilies {K A : Type} {Raw : Nat × Nat → Type}
    (raw : DiagramOperations K A Raw)
    (rules : List (Set (Σ b : Nat × Nat, Raw b × Raw b))) : Prop where
  ruleIdentityStack : rules[14]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨a, _b⟩, f⟩ => equation (raw.stack (raw.identity a) f)
          f))
  ruleStackIdentity : rules[15]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨_a, b⟩, f⟩ => equation (raw.stack f (raw.identity b))
          f))
  ruleIdentityTensor : rules[18]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨a, b⟩, f⟩ => equation (shift (Nat.zero_add a) (Nat.zero_add b) (raw.tensor (raw.identity 0) f))
          f))
  ruleTensorIdentity : rules[19]? = some (Set.range (fun (args : Σ b : (Nat × Nat), Raw b) =>
      match args with
      | ⟨⟨_a, _b⟩, f⟩ => equation (raw.tensor f (raw.identity 0))
          f))
  ruleTensorZero : rules[29]? = some (Set.range
    (fun (args : Σ a b c d : Nat, Raw (a, b)) =>
      match args with
      | ⟨a, b, c, d, f⟩ => equation (raw.tensor f (raw.zero (c, d)))
          (raw.zero (a + c, b + d))))


run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.VerticalFamilies
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.VerticalFamilies: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_VerticalFamilies {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_verticalLaws_of_families {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
private theorem verticalLaws_of_families {K A : Type} {Raw H : Nat × Nat → Type}
    {raw : DiagramOperations K A Raw} {hom : DiagramOperations K A H}
    {diagram : ∀ {b}, Raw b → H b} {rules : List (Set (Σ b : Nat × Nat, Raw b × Raw b))}
    (P : RuleProjection raw hom diagram {e | ∃ family ∈ rules, e ∈ family})
    (checks : VerticalFamilies raw rules) : VerticalLaws hom := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact P.identity_stack 0 0 (fun f => memberAt checks.ruleIdentityStack ⟨(0, 0), f⟩)
  · exact P.stack_identity 1 1 (fun f => memberAt checks.ruleStackIdentity ⟨(1, 1), f⟩)
  · intro f
    exact P.identity_tensor 1 1 (fun g => memberAt checks.ruleIdentityTensor ⟨(1, 1), g⟩) f
  · exact P.tensor_identity 0 0 (fun f => memberAt checks.ruleTensorIdentity ⟨(0, 0), f⟩)
  · exact P.tensor_identity 1 1 (fun f => memberAt checks.ruleTensorIdentity ⟨(1, 1), f⟩)
  · exact P.tensor_zero 1 1 0 0 (fun f => memberAt checks.ruleTensorZero ⟨1, 1, 0, 0, f⟩)


run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.verticalLaws_of_families
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.verticalLaws_of_families: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_verticalLaws_of_families {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_verticalLaws_from_certificates {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
private theorem verticalLaws_from_certificates :
∀ (K : Type) (A : Type) [Field K] [Ring A] [Algebra K A],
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
    VerticalFamilies raw rules →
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
  VerticalLaws hom := by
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
  exact verticalLaws_of_families P checks

run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.verticalLaws_from_certificates
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.verticalLaws_from_certificates: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_verticalLaws_from_certificates {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_verticalOperations {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
private noncomputable def verticalOperations (K A : Type) [Field K] [Ring A] [Algebra K A]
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



run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.verticalOperations
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.verticalOperations: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_verticalOperations {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_verticalLaws {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 4000000 in
private theorem verticalLaws (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) :
    VerticalLaws (verticalOperations K A F) := by
  let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
  let apply := presentation.1
  let zeroAt (b : Nat × Nat) := apply (.inr (.inl (.inl b))) (fun j => Fin.elim0 j)
  let Hom : Nat × Nat → Type _ := fun b => type_of% (zeroAt b)
  -- Specialize the checked RuleProjection lemmas to the native descent,
  -- defining-relations and raw-representative certificates.
  exact verticalLaws_from_certificates K A
    (Hom := Hom) (diagram := fun {_} t => Quotient.mk _ t) apply
    presentation.2.down.1 presentation.2.down.2.1 presentation.2.down.2.2.2.1
    ⟨rfl, rfl, rfl, rfl, rfl⟩

end ThroughStringWitness

namespace ThroughStringWitness
open AffineFrobeniusBrauerPresentation


run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.verticalLaws
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.verticalLaws: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_verticalLaws {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_reduce_vertical_composite {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
private theorem reduce_vertical_composite {K A : Type} {H : Nat × Nat → Type}
    (op : DiagramOperations K A H) (laws : VerticalLaws op)
    (label : A) (bubble : H (0, 0))
    (interchange :
      op.stack (a := 1) (b := 1) (c := 1)
        (op.tensor (a := 1) (b := 1) (c := 0) (d := 0) (op.token label) (op.identity 0))
        (op.tensor (a := 1) (b := 1) (c := 0) (d := 0) (op.identity 1) bubble) =
      op.tensor (a := 1) (b := 1) (c := 0) (d := 0)
        (op.stack (op.token label) (op.identity 1))
        (op.stack (op.identity 0) bubble)) :
    let I := op.identity
    let S := op.stack (a := 1) (b := 1) (c := 1)
    let T := op.tensor (a := 1) (b := 1) (c := 0) (d := 0)
    let L := op.tensor (a := 0) (b := 0) (c := 1) (d := 1)
    let U := op.tensor (a := 0) (b := 0) (c := 0) (d := 0)
    S (S (S (S (L (I 0) (S (op.token label) (I 1))) (I 1))
      (T (I 1) (U bubble (I 0)))) (I 1)) (L (I 0) (I 1)) =
      T (op.token label) bubble := by
  dsimp only
  rw [laws.identity_tensor (op.stack (op.token label) (op.identity 1)),
    laws.identity_tensor (op.identity 1), laws.stack_identity, laws.stack_identity,
    laws.stack_identity, laws.tensor_unit, laws.stack_identity]
  rw [laws.tensor_identity, laws.stack_identity, laws.unit_stack] at interchange
  exact interchange

end ThroughStringWitness
namespace ThroughStringWitness
open AffineFrobeniusBrauerPresentation

-- Use the presentation and rendering certificates through their types.


run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.reduce_vertical_composite
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.reduce_vertical_composite: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_reduce_vertical_composite {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_nativeThroughMember {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
/-- Render the actual singleton cut and use it as the witness in D's certified range.
The generic calculation uses the returned representative, the empty word and
singleton boundary lists, both partner equations, the positive labels and Even 0,
and all eight operations on the native quotient. -/
private theorem nativeThroughMember :
∀ (K : Type) (A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
  (F : _root_.SymmetricInvolutiveFrobeniusData K A)
  (purelyEven : F.1 1 = ⊥) (JPlus JMinus : Type),
  let Eigenspace (eigenvalue : K) : _root_.Submodule K A :=
    _root_.Module.End.eigenspace F.2.2.1 eigenvalue
  ∀ (BPlus : _root_.Module.Basis JPlus K (Eigenspace 1))
    (BMinus : _root_.Module.Basis JMinus K (Eigenspace (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (BPlus i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (BMinus i : A) ∈ F.1 p),
  let r : _root_.Nat := 1
  let s : _root_.Nat := 1
  let Endpoint := _root_.Fin (r + s)
  let Matching := {p : _root_.Equiv.Perm Endpoint //
    _root_.Function.Involutive p ∧ ∀ i : Endpoint, p i ≠ i}
  let StringOf (m : Matching) := {i : Endpoint // i < m.1 i}
  let component (m : Matching) (i : Endpoint) : StringOf m :=
    ⟨_root_.Min.min i (m.1 i), by
      rcases _root_.lt_or_gt_of_ne (_root_.Ne.symm (m.2.2 i)) with h | h
      · rw [_root_.min_eq_left (_root_.le_of_lt h)]
        exact h
      · rw [_root_.min_eq_right (_root_.le_of_lt h), m.2.1 i]
        exact h⟩
  let bottom (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange r).map (fun i => (component m (_root_.Fin.castAdd s i)).1)
  let top (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange s).map (fun i => (component m (_root_.Fin.natAdd r i)).1)
  -- A horizontal cut records the component of each wire, in left-to-right order.
  -- A tile swaps adjacent wires, caps adjacent wires, or creates a cup.
  let Move := (Endpoint × Endpoint) ⊕ Endpoint ⊕ Endpoint
  let Tile := _root_.List Endpoint × _root_.List Endpoint × Move
  let inputWires : Move → _root_.List Endpoint :=
    fun
    | .inl (a, b) => [a, b]
    | .inr (.inl a) => [a, a]
    | .inr (.inr _) => []
  let outputWires : Move → _root_.List Endpoint :=
    fun
    | .inl (a, b) => [b, a]
    | .inr (.inl _) => []
    | .inr (.inr a) => [a, a]
  let beforeTile (tile : Tile) : _root_.List Endpoint :=
    (tile.1 ++ inputWires tile.2.2) ++ tile.2.1
  let afterTile (tile : Tile) : _root_.List Endpoint :=
    (tile.1 ++ outputWires tile.2.2) ++ tile.2.1
  let connects (first last : _root_.List Endpoint) (word : _root_.List Tile) : Prop :=
    (_root_.List.rec (motive := fun _ => _root_.List Endpoint → Prop)
      (fun here => here = last)
      (fun tile _ rest here => here = beforeTile tile ∧ rest (afterTile tile)) word) first
  let bendOn (a : Endpoint) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl _ => _root_.False
    | .inr (.inl b) => b = a
    | .inr (.inr b) => b = a
  let crossingOf (a b : Endpoint) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl (x, y) => (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    | .inr _ => _root_.False
  let allowedTile (m : Matching) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl (a, b) => a ≠ b
    | .inr (.inl a) => a < m.1 a ∧ a.val < r ∧ (m.1 a).val < r
    | .inr (.inr a) => a < m.1 a ∧ r ≤ a.val ∧ r ≤ (m.1 a).val
  let NormalWord (m : Matching) (word : _root_.List Tile) : Prop :=
    (∀ tile ∈ word, allowedTile m tile) ∧
    (∀ a : Endpoint, (word.filter (fun tile =>
      @_root_.Decidable.decide (bendOn a tile) (_root_.Classical.propDecidable _))).length ≤ 1) ∧
    (∀ a b : Endpoint, (word.filter (fun tile =>
      @_root_.Decidable.decide (crossingOf a b tile) (_root_.Classical.propDecidable _))).length ≤ 1)
  let Label := JPlus ⊕ JMinus
  let labelValue : Label → A := fun
    | .inl i => BPlus i
    | .inr i => BMinus i
  let Mark := Label × _root_.Nat
  let Bubble := {mark : Mark //
    match mark.1 with
    | .inl _ => _root_.Even mark.2
    | .inr _ => _root_.Odd mark.2}
  let isCup (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inr _) => _root_.True
    | _ => _root_.False
  let isCap (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inl _) => _root_.True
    | _ => _root_.False
  -- Each cup-cap pair straddles the bubble row, in either vertical order.
  let InBand (lower upper : _root_.List Tile) : Prop :=
    ∀ cupTile ∈ lower ++ upper, ∀ capTile ∈ lower ++ upper,
      isCup cupTile → isCap capTile →
      (cupTile ∈ lower ∧ capTile ∈ upper) ∨ (cupTile ∈ upper ∧ capTile ∈ lower)
  let Representative (m : Matching) :=
    {word : _root_.List Tile //
      connects (bottom m) (top m) word ∧ NormalWord m word}
  let Cut (m : Matching) (rep : Representative m) :=
    Σ middle : _root_.List Endpoint,
      {halves : _root_.List Tile × _root_.List Tile //
        rep.1 = halves.1 ++ halves.2 ∧
        connects (bottom m) middle halves.1 ∧ connects middle (top m) halves.2}
  let Fits (m : Matching) (rep : Representative m) (cut : Cut m rep)
      (bubbles : _root_.List Bubble) : Prop :=
    bubbles ≠ [] → InBand cut.2.1.1 cut.2.1.2
  let Decorations (m : Matching) (rep : Representative m) :=
    Σ marks : StringOf m → Mark, Σ bubbles : _root_.List Bubble,
      {cut : Cut m rep // Fits m rep cut bubbles}
  let atCut (m : Matching) (rep : Representative m)
      (marks : StringOf m → Mark) (bubbles : _root_.List Bubble)
      (cut : Cut m rep) (fits : Fits m rep cut bubbles) : Decorations m rep :=
    ⟨marks, bubbles, cut, fits⟩
  let withoutBubbles (m : Matching) (rep : Representative m)
      (marks : StringOf m → Mark) : Decorations m rep :=
    let lastCut : Cut m rep :=
      ⟨top m, (rep.1, []), (_root_.List.append_nil rep.1).symm, rep.2.1, rfl⟩
    atCut m rep marks [] lastCut (fun h => _root_.False.elim (h rfl))
  let Diagram (representative : ∀ m : Matching, Representative m) :=
    Σ m : Matching, Decorations m (representative m)
  let renderIn {H : _root_.Nat × _root_.Nat → Type _}
      (identity : ∀ n : _root_.Nat, H (n, n))
      (cup : H (0, 2)) (cap : H (2, 0)) (cross : H (2, 2)) (dot : H (1, 1))
      (token : A → H (1, 1))
      (stack : ∀ {a b c : _root_.Nat}, H (a, b) → H (b, c) → H (a, c))
      (tensor : ∀ {a b c d : _root_.Nat}, H (a, b) → H (c, d) → H (a + c, b + d))
      (representative : ∀ m : Matching, Representative m)
      (d : Diagram representative) : H (r, s) :=
    let shift {a b c d : _root_.Nat} (h : a = c) (k : b = d) (f : H (a, b)) : H (c, d) :=
      _root_.Eq.mp (_root_.congrArg (fun n => H (n, d)) h)
        (_root_.Eq.mp (_root_.congrArg (fun n => H (a, n)) k) f)
    let frame {a b : _root_.Nat} (left right : _root_.List Endpoint) (f : H (a, b)) :
        H (left.length + a + right.length, left.length + b + right.length) :=
      tensor (tensor (identity left.length) f) (identity right.length)
    let width (left wires right : _root_.List Endpoint) :
        left.length + wires.length + right.length = ((left ++ wires) ++ right).length := by
      simp only [_root_.List.length_append]
    let drawTile (tile : Tile) : H ((beforeTile tile).length, (afterTile tile).length) :=
      match tile with
      | (left, right, .inl (a, b)) =>
        shift (width left [a, b] right) (width left [b, a] right) (frame left right cross)
      | (left, right, .inr (.inl a)) =>
        shift (width left [a, a] right) (width left [] right) (frame left right cap)
      | (left, right, .inr (.inr a)) =>
        shift (width left [] right) (width left [a, a] right) (frame left right cup)
    let drawWord (last : _root_.List Endpoint) (word : _root_.List Tile) :
        ∀ first : _root_.List Endpoint, connects first last word → H (first.length, last.length) :=
      _root_.List.rec (motive := fun word =>
        ∀ first : _root_.List Endpoint, connects first last word → H (first.length, last.length))
        (fun first h => shift (_root_.congrArg _root_.List.length h.symm) rfl (identity last.length))
        (fun tile _ drawRest first h =>
          stack (shift (_root_.congrArg _root_.List.length h.1.symm) rfl (drawTile tile))
            (drawRest (afterTile tile) h.2)) word
    let dotPower : _root_.Nat → H (1, 1) :=
      _root_.Nat.rec (identity 1) (fun _ power => stack power dot)
    let tokenWithDots (mark : Mark) : H (1, 1) :=
      stack (token (labelValue mark.1)) (dotPower mark.2)
    let row : ∀ n : _root_.Nat, (_root_.Fin n → H (1, 1)) → H (n, n) :=
      _root_.Nat.rec (fun _ => identity 0)
        (fun n preceding atPosition =>
          tensor (preceding (fun i => atPosition (_root_.Fin.castSucc i))) (atPosition (_root_.Fin.last n)))
    let bubbleMorphism (b : Bubble) : H (0, 0) :=
      stack (stack cup (tensor (identity 1) (tokenWithDots b.1))) cap
    let bubbleRow (bubbles : _root_.List Bubble) : H (0, 0) :=
      bubbles.foldr (fun b rest => tensor (bubbleMorphism b) rest) (identity 0)
    let m := d.1
    let marks := d.2.1
    -- Definition 4.3 permits a fixed order for each bubble chain.
    -- Multiset.toList chooses one list per permutation class, retaining multiplicities.
    let bubbles : _root_.List Bubble :=
      _root_.Multiset.toList (d.2.2.1 : _root_.Multiset Bubble)
    let cut := d.2.2.2.1
    let middle := cut.1
    let halves := cut.2
    let lowerMarks : H (r, r) := row r (fun i =>
      let j := _root_.Fin.castAdd s i
      let partner := m.1 j
      if r ≤ partner.val ∨ partner < j then tokenWithDots (marks (component m j))
      else identity 1)
    let upperMarks : H (s, s) := row s (fun i =>
      let j := _root_.Fin.natAdd r i
      let partner := m.1 j
      if r ≤ partner.val ∧ j < partner then tokenWithDots (marks (component m j))
      else identity 1)
    let lowerWord : H (r, middle.length) :=
      shift (by simp [bottom]) rfl (drawWord middle halves.1.1 (bottom m) halves.2.2.1)
    let upperWord : H (middle.length, s) :=
      shift rfl (by simp [top]) (drawWord (top m) halves.1.2 middle halves.2.2.2)
    stack (stack (stack (stack lowerMarks lowerWord)
      (tensor (identity middle.length) (bubbleRow bubbles))) upperWord) upperMarks
  let P := _root_.AffineFrobeniusBrauerPresentation K A F
  let typeOf {T : Type _} (_ : T) : Type _ := T
  let Hom (b : _root_.Nat × _root_.Nat) := typeOf (P.1 (.inr (.inl (.inl b))) (fun i => _root_.Fin.elim0 i))
  let identity (n : _root_.Nat) : Hom (n, n) := P.1 (.inl (.inl n)) (fun i => _root_.Fin.elim0 i)
  let cup : Hom (0, 2) := P.1 (.inl (.inr (.inl 0))) (fun i => _root_.Fin.elim0 i)
  let cap : Hom (2, 0) := P.1 (.inl (.inr (.inl 1))) (fun i => _root_.Fin.elim0 i)
  let cross : Hom (2, 2) := P.1 (.inl (.inr (.inl 2))) (fun i => _root_.Fin.elim0 i)
  let dot : Hom (1, 1) := P.1 (.inl (.inr (.inl 3))) (fun i => _root_.Fin.elim0 i)
  let token (a : A) : Hom (1, 1) := P.1 (.inl (.inr (.inr a))) (fun i => _root_.Fin.elim0 i)
  let stack {a b c : _root_.Nat} (lower : Hom (a, b)) (upper : Hom (b, c)) : Hom (a, c) :=
    P.1 (.inr (.inr (.inl (a, b, c))))
      (fun i => _root_.Fin.cases lower (fun j => _root_.Fin.cases upper (fun k => _root_.Fin.elim0 k) j) i)
  let tensor {a b c d : _root_.Nat} (left : Hom (a, b)) (right : Hom (c, d)) : Hom (a + c, b + d) :=
    P.1 (.inr (.inr (.inr ((a, b), (c, d)))))
      (fun i => _root_.Fin.cases left (fun j => _root_.Fin.cases right (fun k => _root_.Fin.elim0 k) j) i)
  let evaluate (representative : ∀ m : Matching, Representative m) :
      Diagram representative → Hom (r, s) :=
    renderIn (H := Hom) identity cup cap cross dot token (@stack) (@tensor) representative
  let constructD := _root_.DecoratedBrauerMatchingSet K A F JPlus JMinus
    BPlus BMinus plusHomogeneous minusHomogeneous 1 1
  ∀ givenRepresentative : (∀ m : Matching, Representative m),
  let result := constructD givenRepresentative
  let representative := result.1
  ∀ (m : Matching)
    (partnerBottom : m.1 0 = 1) (partnerTop : m.1 1 = 0)
    (emptyWord : (representative m).1 = [])
    (bottomEq : bottom m = [0]) (topEq : top m = [0])
    (a : A) (iOne iA : JPlus) (evenZero : Even (0 : Nat))
    (oneLabel : (BPlus iOne : A) = 1) (bubbleLabel : (BPlus iA : A) = a),
  let marks : StringOf m → Mark := fun _ => (.inl iOne, 0)
  let bubble : Bubble := ⟨(.inl iA, 0), evenZero⟩
  let cut : Cut m (representative m) :=
    ⟨[0], ([], []), emptyWord, bottomEq, topEq.symm⟩
  let fits : Fits m (representative m) cut [bubble] :=
    fun _ _ member => (List.not_mem_nil member).elim
  let d : Diagram representative := ⟨m, marks, [bubble], cut, fits⟩
  let mark := stack (token (BPlus iOne : A)) (identity 1)
  let closure : Hom (0,0) :=
    stack (stack cup (tensor (identity 1)
      (stack (token (BPlus iA : A)) (identity 1)))) cap
  let flat : Hom (1, 1) :=
    stack (stack (stack (stack (tensor (identity 0) mark) (identity 1))
      (tensor (identity 1) (tensor closure (identity 0)))) (identity 1))
      (tensor (identity 0) (identity 1))
  let R := _root_.RightTokenClosure K A F purelyEven
  let f : Hom (1, 1) := (@tensor 1 1 0 0) (token 1) (R.1 0 a)
  f ∈ result.2.2.1
 := by
  intro K A instField instRing instAlg F purelyEven JPlus JMinus
  intro Eigenspace BPlus BMinus plusHomogeneous minusHomogeneous r s
  intro Endpoint Matching StringOf component bottom top Move Tile inputWires outputWires
  intro beforeTile afterTile connects bendOn crossingOf allowedTile NormalWord
  intro Label labelValue Mark Bubble isCup isCap InBand Representative Cut Fits
  intro Decorations atCut withoutBubbles Diagram renderIn
  intro P typeOf Hom identity cup cap cross dot token stack tensor evaluate
  intro constructD givenRepresentative result representative
  intro m partnerBottom partnerTop emptyWord bottomEq topEq a iOne iA evenZero oneLabel bubbleLabel
  intro marks bubble cut fits d mark closure flat R f
  clear_value R
  let cert := result.2.2.2
  have nativeEq := cert.1 d
  have calculation := genericSourceThroughRenderer K A F JPlus JMinus
    BPlus BMinus plusHomogeneous minusHomogeneous representative m
    partnerBottom partnerTop emptyWord bottomEq topEq iOne iA evenZero
    Hom identity cup cap cross dot token (@stack) (@tensor)
  -- Use the exact same certified cut for the evaluation and membership.
  have flattened : result.2.1 d = flat := by
    exact (without_expected_type (Eq.trans nativeEq calculation))
  let op : DiagramOperations K A Hom := verticalOperations K A F
  let I := identity
  let S := @stack 1 1 1
  let T := @tensor 1 1 0 0
  let L := @tensor 0 0 1 1
  let U := @tensor 0 0 0 0
  let closureDrawing (label : A) : Hom (0, 0) :=
    stack (stack cup (@tensor 1 1 1 1 (I 1) (S (token label) (I 1)))) cap
  -- The literal drawing is the right-leg closure of the same presented
  -- category. Relabel its zero-dot token by the positive-basis equality.
  have nativeClosure := R.2.1 0 a
  have relabeledClosure := congrArg closureDrawing bubbleLabel
  have reverseClosure := Eq.symm nativeClosure
  have rightClosure : closure = R.1 0 a := by
    exact (without_expected_type (Eq.trans relabeledClosure reverseClosure))
  have relations := R.2
  have evenIdentity := relations.2.2.2.2.2.2.2.1
  have evenToken := relations.2.2.2.2.2.2.2.2.2.2.2.1
  have evenBubble := relations.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have exchange := relations.2.2.2.2.2.2.2.2.2.2.2.2.2.2 1 1 1 0 0 0
  -- Even superinterchange turns the horizontal cut into juxtaposition.
  have disjoint := exchange (token (BPlus iOne : A)) (I 1) (I 0) (R.1 0 a)
    (evenToken _) (evenIdentity 1) (evenIdentity 0) (evenBubble 0 a)
  let placeBubble (c : Hom (0, 0)) : Hom (1, 1) :=
    S (S (S (S (L (I 0) mark) (I 1))
      (T (I 1) (U c (I 0)))) (I 1)) (L (I 0) (I 1))
  have drawn := congrArg placeBubble rightClosure
  let openLabel : A := BPlus iOne
  let bubbleValue : Hom (0, 0) := R.1 0 a
  have unitLaws := verticalLaws K A F
  have reduced : placeBubble bubbleValue = T (token openLabel) bubbleValue := by
    exact (without_expected_type (@reduce_vertical_composite K A Hom op unitLaws openLabel bubbleValue disjoint))
  have unitLabel := congrArg (fun z => T (token z) (R.1 0 a)) oneLabel
  have renderEq : flat = f := by
    exact (without_expected_type (Eq.trans drawn (Eq.trans reduced unitLabel)))
  -- D's range certificate expresses the Definition 4.3 membership directly.
  -- The witness is the same atCut decoration. This avoids transporting the
  -- separate atCut membership proof through a deeply nested dependent term.
  have image := (cert.2.1 f).mpr
  exact image ⟨d, flattened.trans renderEq⟩


run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.nativeThroughMember
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.nativeThroughMember: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_nativeThroughMember {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_decorated_vertical {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
theorem decorated_vertical
    (K A : Type) [instField : Field K] [instRing : Ring A] [instAlg : Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (purelyEven : F.1 1 = ⊥)
    (JPlus JMinus : Type)
    (positive : Module.Basis JPlus K (Module.End.eigenspace F.2.2.1 1))
    (negative : Module.Basis JMinus K (Module.End.eigenspace F.2.2.1 (-1)))
    (hPlus : ∀ i : JPlus, ∃ p : ZMod 2, (positive i : A) ∈ F.1 p)
    (hMinus : ∀ i : JMinus, ∃ p : ZMod 2, (negative i : A) ∈ F.1 p)
    (a : A) (iOne iA : JPlus) (oneLabel : (positive iOne : A) = 1)
    (bubbleLabel : (positive iA : A) = a) (evenZero : Even (0 : Nat)) :
    let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
    let apply := presentation.1
    let Hom : Nat × Nat → Type := fun boundary =>
      type_of% (apply (.inr (.inl (.inl boundary))) (fun j => Fin.elim0 j))
    let R := _root_.RightTokenClosure K A F purelyEven
    let b : Hom (0, 0) := R.1 0 a
    let tokenOne : Hom (1, 1) := apply (.inl (.inr (.inr 1))) (fun j => Fin.elim0 j)
    let tensorOnUnit (left : Hom (1, 1)) (right : Hom (0, 0)) : Hom (1, 1) :=
      apply (.inr (.inr (.inr ((1, 1), (0, 0)))))
        (Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)))
    let f := tensorOnUnit tokenOne b
    let isMember (H : Type) (D : Set H) (z : H) : Prop := z ∈ D
    let constructD := _root_.DecoratedBrauerMatchingSet K A F JPlus JMinus
      positive negative hPlus hMinus 1 1
    ∀ givenRepresentative : representativeFamilyType constructD,
      let D := constructD givenRepresentative
      isMember (Hom (1, 1)) D.2.2.1 f := by
  intro presentation apply Hom R b tokenOne tensorOnUnit f isMember constructD givenRepresentative D
  let m := throughMatching
  have emptyWord := native_word_empty K A F JPlus JMinus positive negative hPlus hMinus D.1 m
  have partnerBottom := partner_bottom m
  have partnerTop := partner_top m
  have bottomEq := bottom_eq m
  have topEq := top_eq m
  -- The native helper has the same D constructor and the same tensor value.
  -- Pass the certified geometry before reducing either presentation.
  exact (without_expected_type (@nativeThroughMember K A instField instRing instAlg F purelyEven JPlus JMinus positive negative hPlus hMinus givenRepresentative m partnerBottom partnerTop emptyWord bottomEq topEq a iOne iA evenZero oneLabel bubbleLabel))

run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.decorated_vertical
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.decorated_vertical: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_decorated_vertical {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_evaluate_vertical {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
theorem evaluate_vertical
    (K A : Type) [Field K] [Ring A] [Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (purelyEven : F.1 1 = ⊥)
    (a : A) :
    let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
    let apply := presentation.1
    let zero (boundary : Nat × Nat) := apply (.inr (.inl (.inl boundary))) (fun j => Fin.elim0 j)
    let Hom : Nat × Nat → Type := fun boundary => type_of% (zero boundary)
    let R := _root_.RightTokenClosure K A F purelyEven
    let b : Hom (0, 0) := R.1 0 a
    let tokenOne : Hom (1, 1) := apply (.inl (.inr (.inr 1))) (fun j => Fin.elim0 j)
    let identity : Hom (1, 1) := apply (.inl (.inl 1)) (fun j => Fin.elim0 j)
    let tensorOnUnit (left : Hom (1, 1)) (right : Hom (0, 0)) : Hom (1, 1) :=
      apply (.inr (.inr (.inr ((1, 1), (0, 0)))))
        (Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)))
    b = zero (0, 0) →
      tensorOnUnit tokenOne b = tensorOnUnit identity b ∧
      tensorOnUnit tokenOne b = zero (1, 1) := by
  intro presentation apply zero Hom R b tokenOne identity tensorOnUnit vanishes
  -- Step 3. The unit-token and tensor-zero equations apply in the same
  -- indexed presentation as the decorated diagram and the bubble.
  have oneToken : tokenOne = identity := R.2.2.2.1
  have tensorZero : tensorOnUnit identity (zero (0, 0)) = zero (1, 1) :=
    (verticalLaws K A F).tensor_zero identity
  exact ⟨congrArg (fun t => tensorOnUnit t b) oneToken,
    (congrArg₂ tensorOnUnit oneToken vanishes).trans tensorZero⟩

end ThroughStringWitness

namespace ThroughStringWitness

-- Assemble the vertical singleton decoration and both evaluation equations
-- with the field, algebra and presentation still symbolic. This keeps the
-- indexed Hom and decorated set from expanding at the concrete C[S3].

run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.evaluate_vertical
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.evaluate_vertical: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_evaluate_vertical {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_assemble_witness {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
private theorem assemble_witness
    (K A : Type) [instField : Field K] [instRing : Ring A] [instAlg : Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (degreeZero : F.1 0 = ⊤) (purelyEven : F.1 1 = ⊥)
    (positive : Module.Basis (Fin 5) K (Module.End.eigenspace F.2.2.1 1))
    (negative : Module.Basis (Fin 1) K (Module.End.eigenspace F.2.2.1 (-1)))
    (a : A) (iOne iA : Fin 5) (oneLabel : (positive iOne : A) = 1)
    (bubbleLabel : (positive iA : A) = a) (evenZero : Even (0 : Nat)) :
  let allEven (z : A) : z ∈ F.1 0 :=
    _root_.Eq.mpr (_root_.congrArg (fun S : _root_.Submodule K A => z ∈ S) degreeZero)
      _root_.Submodule.mem_top
  let constructD := _root_.DecoratedBrauerMatchingSet K A F (_root_.Fin 5) (_root_.Fin 1)
    positive negative
    (fun i => ⟨0, allEven (positive i : A)⟩)
    (fun i => ⟨0, allEven (negative i : A)⟩) 1 1
  let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
  let apply := presentation.1
  let zero (boundary : _root_.Nat × _root_.Nat) :=
    apply (.inr (.inl (.inl boundary))) (fun j => _root_.Fin.elim0 j)
  let Hom : _root_.Nat × _root_.Nat → Type _ := fun boundary => type_of% (zero boundary)
  let b : Hom (0, 0) := (_root_.RightTokenClosure K A F purelyEven).1 0 a
  let identity : Hom (1, 1) := apply (.inl (.inl 1)) (fun j => _root_.Fin.elim0 j)
  let tensor {r s t u : _root_.Nat} (left : Hom (r, s)) (right : Hom (t, u)) : Hom (r + t, s + u) :=
    apply (.inr (.inr (.inr ((r, s), (t, u)))))
      (_root_.Fin.cases left (_root_.Fin.cases right (fun j => _root_.Fin.elim0 j)))
  let token (label : A) : Hom (1, 1) :=
    apply (.inl (.inr (.inr label))) (fun j => _root_.Fin.elim0 j)
  let result (H : Type) (admissible : _root_.Set H) (f bare zero : H) : Prop :=
    f ∈ admissible ∧ f = bare ∧ f = zero
  let tensorOnUnit := @tensor 1 1 0 0
  b = zero (0, 0) →
  (_root_.Exists fun iOne : _root_.Fin 5 => (positive iOne : A) = 1) ∧
  (_root_.Exists fun iA : _root_.Fin 5 => (positive iA : A) = a) ∧
  ∀ givenRepresentative : representativeFamilyType constructD,
    let D := constructD givenRepresentative
    result (Hom (1, 1)) D.2.2.1 (tensorOnUnit (token 1) b)
      (tensorOnUnit identity b) (zero (1, 1)) := by
  intro allEven constructD presentation apply zero Hom b identity tensor token result tensorOnUnit vanishes
  refine ⟨⟨iOne, oneLabel⟩, ⟨iA, bubbleLabel⟩, ?_⟩
  intro givenRepresentative D
  refine ⟨?_, ?_⟩
  · -- Step 2. The exact D range witness is valid for the supplied family.
    let JPlus := Fin 5
    let JMinus := Fin 1
    have hPlus (i : JPlus) : ∃ p : ZMod 2, (positive i : A) ∈ F.1 p :=
      ⟨0, allEven (positive i : A)⟩
    have hMinus (i : JMinus) : ∃ p : ZMod 2, (negative i : A) ∈ F.1 p :=
      ⟨0, allEven (negative i : A)⟩
    exact (without_expected_type (@decorated_vertical K A instField instRing instAlg F purelyEven JPlus JMinus positive negative hPlus hMinus a iOne iA oneLabel bubbleLabel evenZero givenRepresentative))
  · -- Step 3. Use the unit-token and tensor-zero equations in the same Hom.
    exact (without_expected_type (@evaluate_vertical K A instField instRing instAlg F purelyEven a vanishes))
end ThroughStringWitness


run_cmd do
  let axioms ← Lean.collectAxioms ``ThroughStringWitness.assemble_witness
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for ThroughStringWitness.assemble_witness: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_assemble_witness {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL before_DecoratedThroughStringWithZeroBubble {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
theorem DecoratedThroughStringWithZeroBubble : (
let representativeFamilyType {I : Type} {Output : I → Type}
    (_constructor : (i : I) → Output i) : Type := I
let witnessStatement (K A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A)
    (degreeZero : F.1 0 = ⊤) (purelyEven : F.1 1 = ⊥)
    (positive : _root_.Module.Basis (_root_.Fin 5) K (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis (_root_.Fin 1) K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
    (a : A) : Prop :=
  let allEven (z : A) : z ∈ F.1 0 :=
    _root_.Eq.mpr (_root_.congrArg (fun S : _root_.Submodule K A => z ∈ S) degreeZero)
      _root_.Submodule.mem_top
  let constructD := _root_.DecoratedBrauerMatchingSet K A F (_root_.Fin 5) (_root_.Fin 1)
    positive negative
    (fun i => ⟨0, allEven (positive i : A)⟩)
    (fun i => ⟨0, allEven (negative i : A)⟩) 1 1
  let presentation := _root_.AffineFrobeniusBrauerPresentation K A F
  let apply := presentation.1
  let zero (boundary : _root_.Nat × _root_.Nat) :=
    apply (.inr (.inl (.inl boundary))) (fun j => _root_.Fin.elim0 j)
  let Hom : _root_.Nat × _root_.Nat → Type _ := fun boundary => type_of% (zero boundary)
  let b : Hom (0, 0) := (_root_.RightTokenClosure K A F purelyEven).1 0 a
  let identity : Hom (1, 1) := apply (.inl (.inl 1)) (fun j => _root_.Fin.elim0 j)
  let tensor {r s t u : _root_.Nat} (left : Hom (r, s)) (right : Hom (t, u)) : Hom (r + t, s + u) :=
    apply (.inr (.inr (.inr ((r, s), (t, u)))))
      (_root_.Fin.cases left (_root_.Fin.cases right (fun j => _root_.Fin.elim0 j)))
  let token (label : A) : Hom (1, 1) :=
    apply (.inl (.inr (.inr label))) (fun j => _root_.Fin.elim0 j)
  let result (H : Type) (admissible : _root_.Set H) (f bare zero : H) : Prop :=
    f ∈ admissible ∧ f = bare ∧ f = zero
  let tensorOnUnit := @tensor 1 1 0 0
  (_root_.Exists fun iOne : _root_.Fin 5 => (positive iOne : A) = 1) ∧
  (_root_.Exists fun iA : _root_.Fin 5 => (positive iA : A) = a) ∧
  ∀ givenRepresentative : representativeFamilyType constructD,
    let D := constructD givenRepresentative
    result (Hom (1, 1)) D.2.2.1 (tensorOnUnit (token 1) b)
      (tensorOnUnit identity b) (zero (1, 1))
let G := _root_.Equiv.Perm (_root_.Fin 3)
let A := _root_.MonoidAlgebra _root_.Complex G
let data := _root_.ComplexS3GroupAlgebraData
let basis : _root_.Module.Basis G _root_.Complex A := data.2.1
let u : G := data.1.2.1
let v : G := data.1.2.2.1
let h : G := data.1.2.2.2
let a : A := data.2.2.1.1
let trace : _root_.LinearMap (_root_.RingHom.id _root_.Complex) A _root_.Complex :=
  data.2.2.2.1.1
let star : _root_.Module.End _root_.Complex A :=
  _root_.LinearEquiv.toLinearMap data.2.2.2.2.1.1
let grading : _root_.ZMod 2 → _root_.Submodule _root_.Complex A := data.2.2.2.2.2.1
∀ (F : _root_.SymmetricInvolutiveFrobeniusData _root_.Complex A)
  (hF : F.1 = grading ∧ F.2.1 = trace ∧ F.2.2.1 = star)
  (positive : _root_.Module.Basis (_root_.Fin 5) _root_.Complex
    (_root_.Module.End.eigenspace F.2.2.1 (1 : _root_.Complex)))
  (negative : _root_.Module.Basis (_root_.Fin 1) _root_.Complex
    (_root_.Module.End.eigenspace F.2.2.1 (-1 : _root_.Complex))),
  _root_.Set.range (fun i => (positive i : A)) = {basis 1, basis u, basis v, a, basis h + basis h⁻¹} →
  _root_.Set.range (fun i => (negative i : A)) = {basis h - basis h⁻¹} →
  let degreeZero : F.1 0 = ⊤ :=
    _root_.Eq.trans (_root_.congrFun hF.1 (0 : _root_.ZMod 2)) data.2.2.2.2.2.2.1
  let purelyEven : F.1 1 = ⊥ :=
    _root_.Eq.trans (_root_.congrFun hF.1 (1 : _root_.ZMod 2)) data.2.2.2.2.2.2.2
  witnessStatement _root_.Complex A F degreeZero purelyEven positive negative a
) :=
(by
  -- Xiao, Theorem 4.1, steps 2–3. In Definition 4.3 of Samchuck–Schnarch,
  -- arXiv:2403.09103v2, pp. 20–21, the positive label a = (12) − (23)
  -- gives an admissible bubble with zero dots. Step 1 proves its vanishing
  -- by commutator cyclicity in the presented category. The resulting
  -- zero member of the proposed set is the defect in Conjecture 4.4, p. 21.
  -- Assemble the conclusions at the shared local predicate before
  -- specializing to C[S3]. At (1,1), the matching must be the vertical
  -- strand, and the representative certificate forces an empty word.
  -- The empty-word cut supports the bottom token and the single right
  -- bubble. This justifies the manuscript's choice for every given family.
  intro representativeFamilyType witnessStatement
  have witnessFactory :
      ∀ (K A : Type) [Field K] [Ring A] [Algebra K A]
        (F : _root_.SymmetricInvolutiveFrobeniusData K A)
        (degreeZero : F.1 0 = ⊤) (purelyEven : F.1 1 = ⊥)
        (positive : Module.Basis (Fin 5) K (Module.End.eigenspace F.2.2.1 1))
        (negative : Module.Basis (Fin 1) K (Module.End.eigenspace F.2.2.1 (-1)))
        (a : A) (iOne iA : Fin 5) (oneLabel : (positive iOne : A) = 1)
        (bubbleLabel : (positive iA : A) = a) (evenZero : Even (0 : Nat)),
        a ∈ Submodule.span K {c : A | ∃ x y : A, c = x * y - y * x} →
          witnessStatement K A F degreeZero purelyEven positive negative a := by
    intro K A instField instRing instAlg F degreeZero purelyEven positive negative
      a iOne iA oneLabel bubbleLabel evenZero inSpan
    -- Use the same registered span-vanishing clause as
    -- AdmissibleUndottedBubbleVanishes, with the presentation still symbolic.
    have vanishes := (_root_.CyclicTokenClosure K A F purelyEven 0).2.2 a inSpan
    exact (without_expected_type
      (@ThroughStringWitness.assemble_witness K A instField instRing instAlg F
        degreeZero purelyEven positive negative a iOne iA oneLabel bubbleLabel evenZero vanishes))
  intro G A data basis u v h a trace star grading
    F hF positive negative positiveRange negativeRange degreeZero purelyEven
  have oneInRange : (1 : A) ∈ Set.range (fun i => (positive i : A)) := by
    rw [positiveRange]
    have basisOne : basis 1 = (1 : A) := rfl
    rw [← basisOne]
    exact Set.mem_insert _ _
  have aInRange : a ∈ Set.range (fun i => (positive i : A)) := by
    rw [positiveRange]
    exact Set.mem_insert_of_mem (basis 1) (Set.mem_insert_of_mem (basis u)
      (Set.mem_insert_of_mem (basis v) (Set.mem_insert a {basis h + basis h⁻¹})))
  -- Name the two witnesses without eliminating the existentials into
  -- the large concrete goal. This preserves the local predicate application.
  let iOne := Classical.choose oneInRange
  have oneLabel := Classical.choose_spec oneInRange
  let iA := Classical.choose aInRange
  have bubbleLabel := Classical.choose_spec aInRange
  -- Proposition 3.1, equation (7), gives these concrete commutator factors.
  -- Pass their span membership to the factory. This keeps the conversion
  -- of the closure-zero equality symbolic in the same presentation.
  let x : A := basis data.1.1 * basis h⁻¹
  let y : A := basis h
  have commutator : a = x * y - y * x :=
    _root_.AllAlgebraAndBasisHypotheses.2.2.2.2.2.2
  have inSpan : a ∈ Submodule.span Complex {c : A | ∃ x y : A, c = x * y - y * x} :=
    Submodule.subset_span (show a ∈ {c : A | ∃ x y : A, c = x * y - y * x}
      from ⟨x, y, commutator⟩)
  have evenZero : Even (0 : Nat) := ⟨0, rfl⟩
  -- Apply the factory with the exact class arguments carried by F.
  -- The supplied basis vectors still determine the decorations in D.
  exact (without_expected_type (@witnessFactory _root_.Complex A _ _ _ F degreeZero purelyEven positive negative a iOne iA oneLabel bubbleLabel evenZero inSpan)))

run_cmd do
  let axioms ← Lean.collectAxioms ``DecoratedThroughStringWithZeroBubble
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for DecoratedThroughStringWithZeroBubble: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_DECL after_forced_DecoratedThroughStringWithZeroBubble {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_PHASE after_declarations {(← IO.monoMsNow)}"
    (← IO.getStderr).flush


run_cmd do
  let axioms ← Lean.collectAxioms `DecoratedThroughStringWithZeroBubble
  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.all (fun name => permitted.contains name) do
    throwError "Unexpected recursive axioms for DecoratedThroughStringWithZeroBubble: {axioms}"
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_AXIOMS DecoratedThroughStringWithZeroBubble {axioms}"
    (← IO.getStderr).flush

run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"PURE_THROUGH_PHASE after_AX {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

