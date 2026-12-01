import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.GradedMonoid
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Data.W.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Dedup
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.tacticAnalysis.introMerge false

noncomputable def SymmetricInvolutiveFrobeniusData : (∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A], Type _) :=
(fun K A _ _ _ =>
  let sign (i j : ZMod 2) : K := (-1 : K) ^ (ZMod.val i * ZMod.val j)
  Σ grading : ZMod 2 → Submodule K A,
    Σ trace : LinearMap (RingHom.id K) A K,
      { involution : LinearMap (RingHom.id K) A A //
        (2 : K) ≠ 0 ∧
        Module.Finite K A ∧
        DirectSum.IsInternal grading ∧
        SetLike.GradedMonoid grading ∧
        (∀ a : A, a ∈ grading 1 → trace a = 0) ∧
        LinearMap.Nondegenerate (LinearMap.compr₂ (LinearMap.mul K A) trace) ∧
        (∀ (i j : ZMod 2) (a b : A), a ∈ grading i → b ∈ grading j →
          trace (a * b) = sign i j * trace (b * a)) ∧
        (∀ (i : ZMod 2) (a : A), a ∈ grading i → involution a ∈ grading i) ∧
        Function.Involutive (fun a : A => involution a) ∧
        (∀ (i j : ZMod 2) (a b : A), a ∈ grading i → b ∈ grading j →
          involution (a * b) = sign i j • (involution b * involution a)) ∧
        (∀ a : A, trace (involution a) = trace a) })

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
