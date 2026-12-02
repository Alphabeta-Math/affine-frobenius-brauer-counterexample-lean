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
    IO.eprintln s!"RCA_PHASE before_RightTokenClosure_accepted_connection {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

/- DEVELOPMENT DIAGNOSTIC ONLY. Exact accepted endpoint type/value connection. -/
set_option maxHeartbeats 2000000 in
example : (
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
) := RightTokenClosure



run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"RCA_PHASE after_RightTokenClosure_accepted_type_guard {(← IO.monoMsNow)}"
    (← IO.getStderr).flush



run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"RCA_PHASE before_RightTokenClosure_accepted_value_declaration {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
private def acceptedRightTokenClosureValue : (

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
) := (
fun K A _ _ _ F purelyEven => by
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
    (without_expected_type (_root_.RightTokenClosure_sourceRelations K A F purelyEven)))

)

run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"RCA_PHASE after_RightTokenClosure_accepted_value_declaration {(← IO.monoMsNow)}"
    (← IO.getStderr).flush



run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"RCA_PHASE before_RightTokenClosure_accepted_value_guard {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

set_option maxHeartbeats 2000000 in
example : RightTokenClosure = acceptedRightTokenClosureValue := by rfl

run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"RCA_PHASE after_RightTokenClosure_accepted_value_guard {(← IO.monoMsNow)}"
    (← IO.getStderr).flush



run_cmd do
  Lean.Elab.Command.liftIO do
    IO.eprintln s!"RCA_PHASE after_RightTokenClosure_accepted_connection {(← IO.monoMsNow)}"
    (← IO.getStderr).flush

