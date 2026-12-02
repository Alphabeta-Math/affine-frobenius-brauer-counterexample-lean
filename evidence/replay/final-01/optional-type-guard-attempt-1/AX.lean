import BrauerCounterexample

set_option autoImplicit false

set_option relaxedAutoImplicit false

set_option maxHeartbeats 2000000

set_option maxRecDepth 10000

set_option synthInstance.maxHeartbeats 200000

noncomputable section

-- Exact accepted endpoint: SymmetricInvolutiveFrobeniusData

example : (∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A], Type _) := @_root_.SymmetricInvolutiveFrobeniusData

-- Exact accepted endpoint: ComplexS3GroupAlgebraData

example : (let G := Equiv.Perm (Fin 3)
let A := MonoidAlgebra Complex G
Σ permutations : G × G × G × G,
  Σ basis : Module.Basis G Complex A,
    {a : A // a = basis permutations.1 - basis permutations.2.1} ×
    {τ : A →ₗ[Complex] Complex // ∀ z : A, τ z = MonoidAlgebra.coeff z (1 : G)} ×
    {star : A ≃ₗ[Complex] A // ∀ (z : A) (g : G),
      MonoidAlgebra.coeff (star z) g = MonoidAlgebra.coeff z g⁻¹} ×
    {grading : ZMod 2 → Submodule Complex A // grading 0 = ⊤ ∧ grading 1 = ⊥}) := @_root_.ComplexS3GroupAlgebraData

-- Exact accepted endpoint: FiniteGroupAlgebraIdentityTrace

example : (∀ (k : Type*) (G : Type*) [Field k] [Group G] [Finite G],
  let trace : LinearMap (RingHom.id k) (MonoidAlgebra k G) k :=
    LinearMap.comp (Finsupp.lapply (R := k) (M := k) (1 : G))
      (LinearEquiv.toLinearMap (MonoidAlgebra.coeffLinearEquiv k))
  let pairing : LinearMap.BilinForm k (MonoidAlgebra k G) :=
    LinearMap.compr₂ (LinearMap.mul k (MonoidAlgebra k G)) trace
  Module.Finite k (MonoidAlgebra k G) ∧
    (∀ x y z : MonoidAlgebra k G, pairing (x * y) z = pairing x (y * z)) ∧
    LinearMap.BilinForm.IsSymm pairing ∧
    LinearMap.BilinForm.Nondegenerate pairing) := @_root_.FiniteGroupAlgebraIdentityTrace

-- Exact accepted endpoint: AffineFrobeniusBrauerPresentation

example : (∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A]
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
        @ite K (j = i) (Classical.propDecidable (j = i)) 1 0))) := @_root_.AffineFrobeniusBrauerPresentation

-- Exact accepted endpoint: RightTokenClosure

example : (∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A]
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
        stack (tensor x u) (tensor y v) = tensor (stack x y) (stack u v)) }) := @_root_.RightTokenClosure

-- Exact accepted endpoint: DecoratedBrauerMatchingSet

example : (∀ (K : Type*) (A : Type*) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
  (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type*),
  let Eigenspace (eigenvalue : K) : _root_.Submodule K A :=
    _root_.Module.End.eigenspace F.2.2.1 eigenvalue
  ∀ (BPlus : _root_.Module.Basis JPlus K (Eigenspace 1))
    (BMinus : _root_.Module.Basis JMinus K (Eigenspace (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (BPlus i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (BMinus i : A) ∈ F.1 p)
    (r s : _root_.Nat),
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
  -- The source fixes one normal word for every matching.
  ∀ givenRepresentative : (∀ m : Matching, Representative m),
  Σ representative : (∀ m : Matching, Representative m),
    Σ render : Diagram representative → Hom (r, s),
      {D : _root_.Set (Hom (r, s)) //
        (∀ d : Diagram representative, render d = evaluate representative d) ∧
        (∀ f : Hom (r, s), f ∈ D ↔ ∃ d : Diagram representative, render d = f) ∧
        (∀ (m : Matching) (marks : StringOf m → Mark) (bubbles : _root_.List Bubble)
          (cut : Cut m (representative m)) (fits : Fits m (representative m) cut bubbles),
          render ⟨m, atCut m (representative m) marks bubbles cut fits⟩ ∈ D) ∧
        (∀ (m : Matching) (marks : StringOf m → Mark),
          render ⟨m, withoutBubbles m (representative m) marks⟩ ∈ D) ∧
        representative = givenRepresentative}) := @_root_.DecoratedBrauerMatchingSet

-- Exact accepted endpoint: CyclicTokenClosure

example : (∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A]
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
    (∀ c : A, c ∈ commutators → β n c = zero)) := @_root_.CyclicTokenClosure

-- Exact accepted endpoint: AllAlgebraAndBasisHypotheses

example : (let G := Equiv.Perm (Fin 3)
let A := MonoidAlgebra Complex G
let data := _root_.ComplexS3GroupAlgebraData
let t : G := data.1.1
let u : G := data.1.2.1
let v : G := data.1.2.2.1
let h : G := data.1.2.2.2
let basis : Module.Basis G Complex A := data.2.1
let a : A := data.2.2.1.1
let trace : LinearMap (RingHom.id Complex) A Complex := data.2.2.2.1.1
let star : Module.End Complex A := LinearEquiv.toLinearMap data.2.2.2.2.1.1
let grading : ZMod 2 → Submodule Complex A := data.2.2.2.2.2.1
let x : A := basis t * basis h⁻¹
let y : A := basis h
(∃ frobenius : _root_.SymmetricInvolutiveFrobeniusData Complex A,
  frobenius.1 = grading ∧ frobenius.2.1 = trace ∧ frobenius.2.2.1 = star) ∧
(∃ (positive : Module.Basis (Fin 5) Complex (Module.End.eigenspace star (1 : Complex)))
   (negative : Module.Basis (Fin 1) Complex (Module.End.eigenspace star (-1 : Complex))),
  Set.range (fun i => (positive i : A)) = {basis 1, basis u, basis v, a, basis h + basis h⁻¹} ∧
  Set.range (fun i => (negative i : A)) = {basis h - basis h⁻¹} ∧
  (∀ i, (positive i : A) ∈ grading 0) ∧
  (∀ i, (negative i : A) ∈ grading 0)) ∧
a ≠ 0 ∧ star a = a ∧ x * y = basis t ∧ y * x = basis u ∧ a = x * y - y * x) := @_root_.AllAlgebraAndBasisHypotheses

-- Exact accepted endpoint: GroupBasisTraceDuality

example : (let G := Equiv.Perm (Fin 3)
let A := MonoidAlgebra Complex G
let basis : Module.Basis G Complex A := ComplexS3GroupAlgebraData.2.1
let trace : LinearMap (RingHom.id Complex) A Complex :=
  ComplexS3GroupAlgebraData.2.2.2.1.1
let pairing : LinearMap.BilinForm Complex A :=
  LinearMap.compr₂ (LinearMap.mul Complex A) trace
(∀ x y z : A, (x * y) * z = x * (y * z)) ∧
  (∀ x : A, 1 * x = x ∧ x * 1 = x) ∧
  Module.finrank Complex A = 6 ∧
  (∀ g k : G, trace (basis g⁻¹ * basis k) = (if g = k then 1 else 0)) ∧
  LinearMap.BilinForm.Nondegenerate pairing ∧
  (∀ (z : A) (g : G), MonoidAlgebra.coeff z g ≠ 0 →
    trace (z * basis g⁻¹) = MonoidAlgebra.coeff z g ∧
    trace (z * basis g⁻¹) ≠ 0)) := @_root_.GroupBasisTraceDuality

-- Exact accepted endpoint: InversionEigenspaceDescription

example : (let data := _root_.ComplexS3GroupAlgebraData
let t := data.1.1
let u := data.1.2.1
let v := data.1.2.2.1
let h := data.1.2.2.2
let basis := data.2.1
let star := LinearEquiv.toLinearMap data.2.2.2.2.1.1
Module.End.eigenspace star (1 : Complex) =
  Submodule.span Complex {basis 1, basis t, basis u, basis v, basis h + basis (h⁻¹)} ∧
Module.End.eigenspace star (-1 : Complex) =
  Submodule.span Complex {basis h - basis (h⁻¹)}) := @_root_.InversionEigenspaceDescription

-- Exact accepted endpoint: RefutationOfThePrintedUniversalConjecture

example : (let representativeFamilyType {I : Type} {Output : I → Type}
    (_constructor : (i : I) → Output i) : Type := I
let LinearOperations (K : Type) := Σ V : Type, V × (V → V → V) × (K → V → V)
let homOperations (K A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (b : _root_.Nat × _root_.Nat) :
    LinearOperations K :=
  let apply := (_root_.AffineFrobeniusBrauerPresentation K A F).1
  let zero := apply (.inr (.inl (.inl b))) (fun j => _root_.Fin.elim0 j)
  let H := type_of% zero
  let add (x y : H) : H := apply (.inr (.inl (.inr (.inr (.inl b)))))
    (_root_.Fin.cases x (_root_.Fin.cases y (fun j => _root_.Fin.elim0 j)))
  let scale (c : K) (x : H) : H :=
    apply (.inr (.inl (.inr (.inl (b, c))))) (_root_.Fin.cases x (fun j => _root_.Fin.elim0 j))
  ⟨H, zero, add, scale⟩
let hasLinearStructure (K : Type) [_root_.Field K] (H : LinearOperations K)
    (property : (additive : _root_.AddCommMonoid H.1) → @_root_.Module K H.1 _ additive → Prop) :
    Prop :=
  ∃ (additive : _root_.AddCommMonoid H.1) (module : @_root_.Module K H.1 _ additive),
    (letI := additive; (0 : H.1) = H.2.1 ∧ (fun x y : H.1 => x + y) = H.2.2.1) ∧
    (letI := additive; letI := module; (fun (c : K) (x : H.1) => c • x) = H.2.2.2) ∧
    property additive module
let independent (K : Type) [_root_.Field K] (H : LinearOperations K) (D : _root_.Set H.1) : Prop :=
  hasLinearStructure K H (fun additive module =>
    letI := additive
    letI := module
    _root_.LinearIndepOn K (_root_.id : H.1 → H.1) D)
let isBasis (K : Type) [_root_.Field K] (H : LinearOperations K) (D : _root_.Set H.1) : Prop :=
  hasLinearStructure K H (fun additive module =>
    letI := additive
    letI := module
    _root_.LinearIndepOn K (_root_.id : H.1 → H.1) D ∧ _root_.Submodule.span K D = ⊤)
let decoratedSet (K A : Type) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type)
    (positive : _root_.Module.Basis JPlus K (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis JMinus K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (positive i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (negative i : A) ∈ F.1 p)
    (r s : _root_.Nat) :=
  let constructD := _root_.DecoratedBrauerMatchingSet K A F JPlus JMinus positive negative
    plusHomogeneous minusHomogeneous r s
  fun (givenRepresentative : representativeFamilyType constructD) =>
    (constructD givenRepresentative).2.2.1
let smallUniverseInstance : Prop :=
  ∀ (K A : Type 0) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
    (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type 0)
    (positive : _root_.Module.Basis JPlus K (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis JMinus K (_root_.Module.End.eigenspace F.2.2.1 (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (positive i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (negative i : A) ∈ F.1 p)
    (r s : _root_.Nat),
    ∀ givenRepresentative : representativeFamilyType
      (decoratedSet K A F JPlus JMinus positive negative plusHomogeneous minusHomogeneous r s),
    isBasis K (homOperations K A F (r, s))
      (decoratedSet K A F JPlus JMinus positive negative plusHomogeneous minusHomogeneous r s
        givenRepresentative)
let G := _root_.Equiv.Perm (_root_.Fin 3)
let A := _root_.MonoidAlgebra _root_.Complex G
let data := _root_.ComplexS3GroupAlgebraData
let basis : _root_.Module.Basis G _root_.Complex A := data.2.1
let u : G := data.1.2.1
let v : G := data.1.2.2.1
let h : G := data.1.2.2.2
let a : A := data.2.2.1.1
let trace : _root_.LinearMap (_root_.RingHom.id _root_.Complex) A _root_.Complex := data.2.2.2.1.1
let star : _root_.Module.End _root_.Complex A :=
  _root_.LinearEquiv.toLinearMap data.2.2.2.2.1.1
let grading : _root_.ZMod 2 → _root_.Submodule _root_.Complex A := data.2.2.2.2.2.1
(∃ (F : _root_.SymmetricInvolutiveFrobeniusData _root_.Complex A)
    (hF : F.1 = grading ∧ F.2.1 = trace ∧ F.2.2.1 = star)
    (positive : _root_.Module.Basis (_root_.Fin 5) _root_.Complex
      (_root_.Module.End.eigenspace F.2.2.1 1))
    (negative : _root_.Module.Basis (_root_.Fin 1) _root_.Complex
      (_root_.Module.End.eigenspace F.2.2.1 (-1))),
  _root_.Set.range (fun i => (positive i : A)) = {basis 1, basis u, basis v, a, basis h + basis h⁻¹} ∧
  _root_.Set.range (fun i => (negative i : A)) = {basis h - basis h⁻¹} ∧
  (let degreeZero : F.1 0 = ⊤ :=
    _root_.Eq.trans (_root_.congrFun hF.1 (0 : _root_.ZMod 2)) data.2.2.2.2.2.2.1
  let allEven (x : A) : x ∈ F.1 0 :=
    _root_.Eq.mpr (_root_.congrArg (fun S : _root_.Submodule _root_.Complex A => x ∈ S) degreeZero)
      _root_.Submodule.mem_top
  let H := homOperations _root_.Complex A F (1, 1)
  let choicesD := decoratedSet _root_.Complex A F (_root_.Fin 5) (_root_.Fin 1) positive negative
    (fun i => ⟨0, allEven (positive i : A)⟩)
    (fun i => ⟨0, allEven (negative i : A)⟩) 1 1
  ∃ givenRepresentative : representativeFamilyType choicesD,
    let D := choicesD givenRepresentative
    H.2.1 ∈ D ∧ ¬ independent _root_.Complex H D ∧ ¬ isBasis _root_.Complex H D)) ∧
¬ smallUniverseInstance) := @_root_.RefutationOfThePrintedUniversalConjecture

-- Exact accepted endpoint: AdmissibleUndottedBubbleVanishes

example : (let bubbleVanishes (K : Type) (A : Type) [Field K] [Ring A] [Algebra K A]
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
  (a ∈ Set.range (fun i => (positive i : A)) ∧ Even (0 : Nat)) ∧ bubbleVanishes Complex A F purelyEven a) := @_root_.AdmissibleUndottedBubbleVanishes

-- Exact accepted endpoint: DecoratedThroughStringWithZeroBubble

example : (let representativeFamilyType {I : Type} {Output : I → Type}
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
  witnessStatement _root_.Complex A F degreeZero purelyEven positive negative a) := @_root_.DecoratedThroughStringWithZeroBubble

-- Exact accepted endpoint: RegularInductionGroupDotAndInverseBend

example : (let G := Equiv.Perm (Fin 3)
let A := MonoidAlgebra Complex G
let a : A := ComplexS3GroupAlgebraData.2.2.1.1
let star : A ≃ₗ[Complex] A := ComplexS3GroupAlgebraData.2.2.2.2.1.1
let H : Subgroup G := ⊥
let K : Subgroup G := ⊤
let strand : MackeyDiagrams.ConjEmbedding H K :=
  MackeyDiagrams.ConjEmbedding.ofConjugator (1 : G) (fun _ => Subgroup.mem_top _)
let reindex : MonoidAlgebra Complex K ≃+* A :=
  MonoidAlgebra.mapDomainRingEquiv Complex (Subgroup.topEquiv (G := G))
∃ index : MackeyDiagrams.Dot strand strand ≃ G,
  let coords : MackeyDiagrams.DotLabel Complex strand strand ≃ₗ[Complex] G →₀ Complex :=
    Finsupp.domLCongr index
  let label : MackeyDiagrams.DotLabel Complex strand strand :=
    LinearEquiv.symm coords (MonoidAlgebra.coeff a)
  let drawing := MackeyDiagrams.DotLabel.upDrawing label
  let action := MackeyDiagrams.Biset.Hom.toLinearMap
    (MackeyDiagrams.ScopedDiagram.eval (MackeyDiagrams.LabelledDrawing.interpret drawing))
  (∀ d : MackeyDiagrams.Dot strand strand,
    index d = Subgroup.topEquiv (MackeyDiagrams.Dot.element d)) ∧
  (∀ z : A,
    reindex (MonoidAlgebra.ofCoeff (action (MonoidAlgebra.coeff (RingEquiv.symm reindex z)))) =
      z * a) ∧
  (∀ c : MackeyDiagrams.DotLabel Complex strand strand,
    coords (Finsupp.mapDomain MackeyDiagrams.Dot.inverse c) =
      MonoidAlgebra.coeff (star (MonoidAlgebra.ofCoeff (coords c))))) := @_root_.RegularInductionGroupDotAndInverseBend

-- Exact accepted endpoint: TokenClosureFactorsThroughCommutatorQuotient

example : (∀ (K : Type*) (A : Type*) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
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
        descend (k • x + l • y) = add (scale k (descend x)) (scale l (descend y)))) := @_root_.TokenClosureFactorsThroughCommutatorQuotient

end

#print axioms SymmetricInvolutiveFrobeniusData
#print axioms ComplexS3GroupAlgebraData
#print axioms FiniteGroupAlgebraIdentityTrace
#print axioms AffineFrobeniusBrauerPresentation
#print axioms RightTokenClosure
#print axioms DecoratedBrauerMatchingSet
#print axioms CyclicTokenClosure
#print axioms AllAlgebraAndBasisHypotheses
#print axioms GroupBasisTraceDuality
#print axioms InversionEigenspaceDescription
#print axioms RefutationOfThePrintedUniversalConjecture
#print axioms AdmissibleUndottedBubbleVanishes
#print axioms DecoratedThroughStringWithZeroBubble
#print axioms RegularInductionGroupDotAndInverseBend
#print axioms TokenClosureFactorsThroughCommutatorQuotient
#print axioms MackeyDiagrams.DotLabel.upDrawing_basis
#print axioms MackeyDiagrams.DotLabel.downDrawing_basis
#print axioms MackeyDiagrams.AlgebraUpDot.eval_apply
#print axioms MackeyDiagrams.Dot.inverse
#print axioms CupCapDotSlides
