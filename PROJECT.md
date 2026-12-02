# Project

## SymmetricInvolutiveFrobeniusData: Permitted symmetric involutive Frobenius superalgebra data

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

We use the published revision of \cite{SS}, arXiv:2403.09103v2,
18~September 2025. Its conventions are a field $\Bbbk$ of characteristic
different from two and a finite-dimensional associative unital superalgebra
$A$ with an even functional $\tau:A\to\Bbbk$. The pairing
$(a,b)\mapsto\tau(ab)$ is nondegenerate and satisfies
$\tau(ab)=(-1)^{\bar a\bar b}\tau(ba)$ on homogeneous elements.
An involution is an even \emph{$\Bbbk$-linear} map $\star$ with
\[
 (a^\star)^\star=a,\qquad
 (ab)^\star=(-1)^{\bar a\bar b}b^\star a^\star,\qquad
 \tau(a^\star)=\tau(a).
\]
These are Definitions~2.1--2.2 of \cite[pp.~4--5]{SS}. In particular
commutativity of $A$ is not a hypothesis.

[Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture, p. 1, §1, base field, graded algebra, Frobenius form and involution; comparator arXiv:2403.09103v2, §2.1 and Definitions 2.1–2.2, pp. 4–5. Verbatim LaTeX from the Alphabeta project source.](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/5c9b16a774da4c99a5cc34b7aa69845ccbd6bd89/english/affine-frobenius-brauer-counterexample.tex#L77-L90)

### Lean statement

Translation source: portal. Alphabeta item SymmetricInvolutiveFrobeniusData is the new manuscript’s §1 definition of the permitted data, with arXiv:2403.09103v2, Definitions 2.1–2.2, as context. The owner’s request specifies coefficient-preserving linear inversion for the later complex group-algebra example. Here the involution is linear over the arbitrary base field, and the grading allows odd elements. The defect report records a two-dot zero-bubble counterexample to Conjecture 4.4, while the new manuscript uses a zero-dot witness. The report identifies no defect in the permitted-data conventions. Portal item (https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/5c9b16a774da4c99a5cc34b7aa69845ccbd6bd89/english/affine-frobenius-brauer-counterexample.tex#L77-L90). Defect report (https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md). [Defect report](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md).

```lean
def SymmetricInvolutiveFrobeniusData : ∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A], Type _ := fun K A _ _ _ =>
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
        (∀ a : A, trace (involution a) = trace a) }
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibBilinearProduct (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/SymmetricInvolutiveFrobeniusData.json), [proof](BrauerCounterexample/SymmetricInvolutiveFrobeniusData.lean), [compilation evidence](evidence/SymmetricInvolutiveFrobeniusData-compile.json).

## ComplexS3GroupAlgebraData: Complex S3 group algebra, identity trace and linear inversion

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Let $G=S_3$, with permutations composed right to left, and set
\[
 t=(12),\quad u=(23),\quad v=(13),\quad h=(123),\qquad a=t-u.
\]
We write the same symbol for a permutation and its standard basis
element in $A=\C[G]$. Define
\begin{equation}\label{eq:example}
 \tau\Bigl(\sum_{g\in G}c_g g\Bigr)=c_1,\qquad
 \Bigl(\sum_{g\in G}c_g g\Bigr)^\star=\sum_{g\in G}c_g g^{-1}.
\end{equation}
All elements are even. In particular \eqref{eq:example} does not
conjugate complex coefficients.

[Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture, p. 3, §3, setup through equation (5). Verbatim LaTeX from the Alphabeta project source.](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/5c9b16a774da4c99a5cc34b7aa69845ccbd6bd89/english/affine-frobenius-brauer-counterexample.tex#L198-L209)

### Lean statement

Translation source: portal. Alphabeta project item ComplexS3GroupAlgebraData, Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture, p. 3, §3, setup through equation (5). The pinned portal passage is the sole endpoint source. The owner request specifies the identity-coefficient trace and complex-linear inversion, implemented by reindexing group coefficients. Labels 1, 2 and 3 are encoded as 0, 1 and 2 in Fin 3, so right-to-left multiplication gives h = t * u. The grading is concentrated in degree zero. The checked defect report concerns the printed Conjecture 4.4 and records a zero proposed basis member using an admissible two-dot bubble. The manuscript uses an admissible undotted bubble with the same algebra setup. The report leaves a corrected cocenter-based basis theorem open. https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/5c9b16a774da4c99a5cc34b7aa69845ccbd6bd89/english/affine-frobenius-brauer-counterexample.tex#L198-L209 https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md [Defect report](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md).

```lean
def ComplexS3GroupAlgebraData : let G := Equiv.Perm (Fin 3)
let A := MonoidAlgebra Complex G
Σ permutations : G × G × G × G,
  Σ basis : Module.Basis G Complex A,
    {a : A // a = basis permutations.1 - basis permutations.2.1} ×
    {τ : A →ₗ[Complex] Complex // ∀ z : A, τ z = MonoidAlgebra.coeff z (1 : G)} ×
    {star : A ≃ₗ[Complex] A // ∀ (z : A) (g : G),
      MonoidAlgebra.coeff (star z) g = MonoidAlgebra.coeff z g⁻¹} ×
    {grading : ZMod 2 → Submodule Complex A // grading 0 = ⊤ ∧ grading 1 = ⊥} := let G := Equiv.Perm (Fin 3)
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
    · exact ite_eq_right (by decide)⟩⟩
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMonoidAlgebra, MathlibGroupBasis, MathlibGroupCoordinateEquivalence, MathlibFinitelySupportedCoefficient, MathlibGroupRelabeling, MathlibGroupInversionEquivalence, MathlibReindexedFinsuppCoefficient (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ComplexS3GroupAlgebraData.json), [proof](BrauerCounterexample/ComplexS3GroupAlgebraData.lean), [compilation evidence](evidence/ComplexS3GroupAlgebraData-compile.json).

## FiniteGroupAlgebraIdentityTrace: Identity-coefficient Frobenius pairing of a finite group algebra

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Let $G$ be a finite group and $k$ a field. The bilinear form

$$ \langle x,y\rangle:=\text{the coefficient of }[e]\text{ in }xy $$

on the group algebra $k[G]$ is associative, symmetric, and nondegenerate.
Hence $k[G]$ is a symmetric Frobenius algebra.

[Alphabeta Math item prop-group-algebra-in-defining-characteristic-is-a-symmetric-frobenius-algebra, Statement. Its actual field hypothesis is arbitrary characteristic.](https://github.com/Alphabeta-Math/alphabetamath/blob/363e86f797eea4a7200d9ba311d75b4099d494e4/items/prop-group-algebra-in-defining-characteristic-is-a-symmetric-frobenius-algebra.md#L24-L29)

### Lean statement

Translation source: portal. The plan supplies this endpoint through the Statement of Alphabeta Math item prop-group-algebra-in-defining-characteristic-is-a-symmetric-frobenius-algebra. The Statement quantifies over fields of arbitrary characteristic. Finite dimensionality and the associative, symmetric, nondegenerate identity-coefficient pairing express the symmetric Frobenius conclusion. The owner specifies this trace for the complex S3 example and requires internal vanishing in the presented category for the diagrammatic endpoints. The checked literature report confines its confirmed finding to the zero member in the proposed basis of Definition 4.3 and Conjecture 4.4. https://github.com/Alphabeta-Math/alphabetamath/blob/363e86f797eea4a7200d9ba311d75b4099d494e4/items/prop-group-algebra-in-defining-characteristic-is-a-symmetric-frobenius-algebra.md#L24-L29 [Defect report](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md).

```lean
theorem FiniteGroupAlgebraIdentityTrace : ∀ (k : Type*) (G : Type*) [Field k] [Group G] [Finite G],
  let trace : LinearMap (RingHom.id k) (MonoidAlgebra k G) k :=
    LinearMap.comp (Finsupp.lapply (R := k) (M := k) (1 : G))
      (LinearEquiv.toLinearMap (MonoidAlgebra.coeffLinearEquiv k))
  let pairing : LinearMap.BilinForm k (MonoidAlgebra k G) :=
    LinearMap.compr₂ (LinearMap.mul k (MonoidAlgebra k G)) trace
  Module.Finite k (MonoidAlgebra k G) ∧
    (∀ x y z : MonoidAlgebra k G, pairing (x * y) z = pairing x (y * z)) ∧
    LinearMap.BilinForm.IsSymm pairing ∧
    LinearMap.BilinForm.Nondegenerate pairing
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMonoidAlgebra, MathlibGroupBasis, MathlibInverseCoefficientRecovery, MathlibGroupCoordinateEquivalence, MathlibFinitelySupportedCoefficient, MathlibBilinearProduct, MathlibGroupLinearMapExt, MathlibFiniteOfBasis, MathlibGroupCoefficientProductLeft, MathlibGroupCoefficientProductRight, MathlibLeftInverseCoefficientRecovery (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FiniteGroupAlgebraIdentityTrace.json), [proof](BrauerCounterexample/FiniteGroupAlgebraIdentityTrace.lean), [compilation evidence](evidence/FiniteGroupAlgebraIdentityTrace-compile.json).

## AffineFrobeniusBrauerPresentation: Unspecialized affine Frobenius–Brauer presentation

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

of these spaces. The category $\AB(A,\star)$ is the unspecialized,
strict $\Bbbk$-linear monoidal supercategory of
\cite[Definitions~3.1 and 3.7, pp.~8 and 11]{SS}. It has one generating
object $I$, even cup and cap, a crossing, a linear family of tokens
$\tok_a:I\to I$, and an even affine dot $z:I\to I$.
We impose no bubble specialization parameter $d$ and do not pass to an
incarnation functor.

[Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture, p. 1, §1; exact defining equations and teleporter conventions referenced there are arXiv:2403.09103v2, Definitions 3.1 and 3.7, pp. 8 and 11, with §3.2, pp. 9–11. Verbatim LaTeX from the Alphabeta project source.](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/5c9b16a774da4c99a5cc34b7aa69845ccbd6bd89/english/affine-frobenius-brauer-counterexample.tex#L93-L99)

### Lean statement

Translation source: portal. Source is the Alphabeta item AffineFrobeniusBrauerPresentation, Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture, §1, p. 1. The exact portal text incorporates Definitions 3.1 and 3.7 of arXiv:2403.09103v2. These supply (3.1), (3.2), and (3.10)–(3.12), with teleporter conventions in §3.2. In (3.10) the first term stacks the crossing below the left-leg dot, and the subtracted term stacks the right-leg dot below the crossing. The saved expression already has that tensor order. The revised rule names both placements explicitly. In (3.11) the cap follows the left-leg dot and equals minus the cap following the right-leg dot. The ordinary teleporter uses a homogeneous basis and its trace-left-dual. For the cap–cup teleporter, the left-leg expansion on p. 11 puts the dual token below the cap and the starred basis token above the cup. SymmetricInvolutiveFrobeniusData supplies the field characteristic and the symmetric involutive Frobenius superalgebra hypotheses. The owner request in input.request requires equality inside the unspecialized presented category. The type uses typed linear diagrams modulo the least compatible congruence generated by the source relations, with no bubble specialization parameter, incarnation functor, or faithfulness assumption. The proof fields verify operation descent, the defining relations in the constructed quotient, its equality criterion, surjectivity of the diagram projection, basis homogeneity, and trace left-duality. The defect report records an admissible two-dot zero member of D(1,1) for Conjecture 4.4 and leaves a corrected cocenter-based basis theorem open. It records no defect in the defining presentation. The portal manuscript uses an undotted witness. Lean checked the exact definition against the previously compiled SymmetricInvolutiveFrobeniusData with only propext, Classical.choice, and Quot.sound. https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/5c9b16a774da4c99a5cc34b7aa69845ccbd6bd89/english/affine-frobenius-brauer-counterexample.tex#L93-L99 https://arxiv.org/pdf/2403.09103v2#page=11 https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md [Defect report](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md).

```lean
def AffineFrobeniusBrauerPresentation : ∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A]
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
        @ite K (j = i) (Classical.propDecidable (j = i)) 1 0)) := fun K A _ _ _ F => by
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
      · simp [Module.Basis.repr_self, h])
```

Immediate internal dependencies: SymmetricInvolutiveFrobeniusData.

Existing repository dependencies: none.

Immediate external dependencies: MathlibBasisCoordinate, MathlibNondegenerateToDual, MathlibFreeLinearExtension, MathlibQuotientProjection, MathlibQuotientEquality, MathlibQuotientLift, RetainedBrauerPresentationCheckpoint, MathlibWTypeElim, MathlibDirectSumCollectedBasis, MathlibTraceDualEvaluation, MathlibAddGroupOfRightAxioms, MathlibModuleOfMinimalAxioms (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/AffineFrobeniusBrauerPresentation.json), [proof](BrauerCounterexample/AffineFrobeniusBrauerPresentation.lean), [compilation evidence](evidence/AffineFrobeniusBrauerPresentation-compile.json).

## RightTokenClosure: Actual dotted right-token closure in the presented category

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

For this section suppose $A$ is purely even. Write
$\eta:\one\to I\otimes I$ for the cup and
$\epsilon:I\otimes I\to\one$ for the cap; composition is read right
to left. The source relations give
\begin{align}
 \tok_{\lambda a+\mu b}&=\lambda\tok_a+\mu\tok_b,&
 \tok_1&=\Id_I,& \tok_a\tok_b&=\tok_{ab},\label{eq:tokens}\\
 \epsilon(\tok_a\otimes1)&=\epsilon(1\otimes\tok_{a^\star}),&
 (\tok_a\otimes1)\eta&=(1\otimes\tok_{a^\star})\eta,\label{eq:bends}\\
 z\tok_a&=\tok_a z.\label{eq:dot}
\end{align}
Here \eqref{eq:tokens} and the cap identity are \cite[(3.2), p.~8]{SS};
the cup identity is \cite[Lemma~3.2, (3.4), p.~9]{SS}; and
\eqref{eq:dot} is \cite[(3.12), p.~11]{SS}. All maps involved are even,
so interchange has no super sign. For $n\in\N$ define the actual
right-token closure
\begin{equation}\label{eq:closure}
 \beta_n(a)=\epsilon(1\otimes z^n\tok_a)\eta
       \ \in\End_{\AB(A,\star)}(\one).
\end{equation}
The dot power is above the token. Diagrammatically,

[Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture, p. 2, §2, setup and equation (4) with the purely even hypothesis. Verbatim LaTeX from the Alphabeta project source.](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/5c9b16a774da4c99a5cc34b7aa69845ccbd6bd89/english/affine-frobenius-brauer-counterexample.tex#L127-L147)

### Lean statement

Translation source: portal. Alphabeta item RightTokenClosure, Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture, p. 2, §2, setup and equation (4). This planned item has article set to null. The exact portal excerpt includes the purely even hypothesis and ends after the complete closure formula at “Diagrammatically,”. It cites the token and cap equations in (3.2), the cup equation in Lemma 3.2, (3.4), and dot–token commutation in (3.12) of arXiv:2403.09103v2. The closure stacks the token below the dot power on the right leg between the cup and cap. The power starts at the identity, so degree zero inserts zero dots. https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/5c9b16a774da4c99a5cc34b7aa69845ccbd6bd89/english/affine-frobenius-brauer-counterexample.tex#L127-L147

The owner clarification in input.request places the equality in the unspecialized source category. The construction takes the hom types and operations directly from AffineFrobeniusBrauerPresentation. The shared-slot Lean check reused the exact compiled prerequisite saved in the interrupted draft and checked the definition with the displayed theorem as a section parameter. RightTokenClosure_sourceRelations is the remaining Step 4 proof obligation for the equations, evenness and sign-free interchange of these actual operations. 

The defect report confirms an admissible two-dot zero member of D(1,1) for Conjecture 4.4 and leaves a corrected cocenter-based basis theorem open. Its confirmed finding is scoped to the conjecture. The new manuscript uses an undotted witness later. https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md [Defect report](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md).

```lean
def RightTokenClosure : ∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A]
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
        stack (tensor x u) (tensor y v) = tensor (stack x y) (stack u v)) } := fun K A _ _ _ F purelyEven => by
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
    _root_.RightTokenClosure_sourceRelations K A F purelyEven)
```

Immediate internal dependencies: AffineFrobeniusBrauerPresentation.

Existing repository dependencies: none.

Immediate external dependencies: MathlibInternalGradingSpan (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RightTokenClosure.json), [proof](BrauerCounterexample/RightTokenClosure.lean), [compilation evidence](evidence/RightTokenClosure-compile.json).

## DecoratedBrauerMatchingSet: Definition 4.3 set of decorated Brauer matching morphisms

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Let $E_\pm=\{a:a^\star=\pm a\}$ and fix homogeneous bases $B_\pm$
of these spaces. The category $\AB(A,\star)$ is the unspecialized,
strict $\Bbbk$-linear monoidal supercategory of
\cite[Definitions~3.1 and 3.7, pp.~8 and 11]{SS}. It has one generating
object $I$, even cup and cap, a crossing, a linear family of tokens
$\tok_a:I\to I$, and an even affine dot $z:I\to I$.
We impose no bubble specialization parameter $d$ and do not pass to an
incarnation functor.

The proposed normal forms start with one representative of each Brauer
matching. The representative has no closed components, tokens or dots;
each string has at most one critical point, no self-intersection, and
crosses another string at most once. Each open string is then decorated
with one token from $B_+\cup B_-$ and a nonnegative number of affine dots,
at the endpoint prescribed in \cite[Definition~4.3, pp.~20--21]{SS}.
A bubble chain is added on the right. Its constituent bubbles have
an even number of dots and a token from $B_+$, or an odd number of dots
and a token from $B_-$. Zero dots are allowed. Dots lie just above
their token; tokens near the same boundary are at the same height;
bubbles lie between any cups and caps of the underlying matching.

[Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture, pp. 1–2, §1; exact endpoint, bubble-chain and height conventions in arXiv:2403.09103v2, Definition 4.3 and enclosing text, pp. 20–21. Verbatim LaTeX from the Alphabeta project source.](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/5c9b16a774da4c99a5cc34b7aa69845ccbd6bd89/english/affine-frobenius-brauer-counterexample.tex#L92-L111)

### Lean statement

Translation source: portal. The source is Alphabeta item DecoratedBrauerMatchingSet, Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture, §1, pp. 1–2. The item has article null and its exact portal statement matches lines 92–111 of the pinned manuscript. The preceding representative choice and Definition 4.3 of arXiv:2403.09103v2, pp. 19–21, supply the referenced conventions. https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/5c9b16a774da4c99a5cc34b7aa69845ccbd6bd89/english/affine-frobenius-brauer-counterexample.tex#L92-L111 https://arxiv.org/pdf/2403.09103v2#page=20

Owner amendment DecoratedBrauerMatchingSet treats the fixed complete representative family as source data. The definition returns that family, the renderer into the unspecialized quotient of AffineFrobeniusBrauerPresentation, and its actual range. The proof fields certify the family, renderer, exact range membership, all admissible placements, and the empty-chain members. The two homogeneous bases span the full involution eigenspaces. The renderer places each open-string token at the prescribed boundary endpoint, puts its dots immediately above it, and places the bubble row to the right. Multiset.toList implements a source-permitted fixed order for the bubble chains with multiplicities.

The strict height rule is encoded pairwise. Every cup and cap pair must be on opposite sides of a nonempty bubble row. Both vertical orders are permitted, and the condition is vacuous when either kind of bend is absent. With an empty chain the placement check imposes no constraint. Lean verified the cut between the disjoint lower-right cup and upper-left cap at (2,2), and ruled out cuts putting both bends on the same side in that example. The exact declaration compiled against the existing presentation through the shared slot, and its recursive axiom report lists propext, Classical.choice, and Quot.sound.

The owner’s foundational clarification in input.request, recorded under checkpoint universe-scope-clarification-20261202, applies to the small-universe proposition in the final refutation. This definition retains universe-polymorphic parameters. https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/research/universe-scope-adjudication.md

The linked defect report was read in full and matched the repository copy. It records an admissible two-dot zero member of D(1,1) that refutes printed Conjecture 4.4. The new manuscript uses an undotted witness. The definition here uses the printed admissibility conventions, and the report leaves a corrected cocenter-based basis theorem open. https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md [Defect report](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md).

```lean
def DecoratedBrauerMatchingSet : ∀ (K : Type*) (A : Type*) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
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
        representative = givenRepresentative} := fun K A _ _ _ F JPlus JMinus => by
  intro Eigenspace BPlus BMinus plusHomogeneous minusHomogeneous r s
  intro Endpoint Matching StringOf component bottom top Move Tile inputWires outputWires
  intro beforeTile afterTile connects bendOn crossingOf allowedTile NormalWord
  intro Label labelValue Mark Bubble isCup isCap InBand Representative Cut Fits
  intro Decorations atCut withoutBubbles Diagram renderIn
  intro P typeOf Hom identity cup cap cross dot token stack tensor evaluate
  intro representative
  let render := evaluate representative
  let D := _root_.Set.range render
  exact ⟨representative, render, D, ⟨
    (show ∀ d : Diagram representative, render d = evaluate representative d
      from fun _ => rfl),
    (show ∀ f : Hom (r, s), f ∈ D ↔ ∃ d : Diagram representative, render d = f
      from fun _ => _root_.Iff.rfl),
    (show ∀ (m : Matching) (marks : StringOf m → Mark) (bubbles : _root_.List Bubble)
        (cut : Cut m (representative m)) (fits : Fits m (representative m) cut bubbles),
        render ⟨m, atCut m (representative m) marks bubbles cut fits⟩ ∈ D
      from fun m marks bubbles cut fits =>
        ⟨⟨m, atCut m (representative m) marks bubbles cut fits⟩, rfl⟩),
    (show ∀ (m : Matching) (marks : StringOf m → Mark),
        render ⟨m, withoutBubbles m (representative m) marks⟩ ∈ D
      from fun m marks => ⟨⟨m, withoutBubbles m (representative m) marks⟩, rfl⟩),
    (show representative = representative from rfl)⟩⟩
```

Immediate internal dependencies: AffineFrobeniusBrauerPresentation.

Existing repository dependencies: none.

Immediate external dependencies: RetainedDecoratedBrauerMatchingSetCheck, MathlibFixedBubbleMultisetOrder (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/DecoratedBrauerMatchingSet.json), [proof](BrauerCounterexample/DecoratedBrauerMatchingSet.lean), [compilation evidence](evidence/DecoratedBrauerMatchingSet-compile.json).

## CyclicTokenClosure: Cyclic token closure

Main result; compiled and axiom-checked.

### Article

For this section suppose $A$ is purely even. Write $\eta:\mathbf{1}\to I\otimes I$ for the cup and $\epsilon:I\otimes I\to\mathbf{1}$ for the cap; composition is read right to left.


The source relations give
\begin{align}
 \theta_{\lambda a+\mu b}&=\lambda\theta_a+\mu\theta_b,&
 \theta_1&=\operatorname{id}_I,& \theta_a\theta_b&=\theta_{ab},\tag{1}\\
 \epsilon(\theta_a\otimes1)&=\epsilon(1\otimes\theta_{a^\star}),&
 (\theta_a\otimes1)\eta&=(1\otimes\theta_{a^\star})\eta,\tag{2}\\
 z\theta_a&=\theta_a z.\tag{3}
\end{align}
Here (1) and the cap identity are [1, (3.2), p. 8]; the cup identity is [1, Lemma 3.2, (3.4), p. 9]; and (3) is [1, (3.12), p. 11]. All maps involved are even, so interchange has no super sign. For $n\in\mathbb N$ define the actual right-token closure
\[
 \beta_n(a)=\epsilon(1\otimes z^n\theta_a)\eta\ \in\operatorname{End}_{\mathcal{AB}(A,\star)}(\mathbf{1}).\tag{4}
\]
The dot power is above the token.


Lemma 2.1 (Cyclic token closure). For every $n\in\mathbb N$, the map $a\mapsto\beta_n(a)$ is $\Bbbk$-linear and
\[
 \beta_n(ab)=\beta_n(ba)\qquad(a,b\in A).
\]
In particular it vanishes on the vector subspace $[A,A]$ spanned by associative commutators.

[Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture (2 December 2026), p. 2, §2, relations (1)–(3), closure (4), and Lemma 2.1 (lem:cyclic).](https://raw.githubusercontent.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/main/english/affine-frobenius-brauer-counterexample.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture, p. 2, §2, Lemma 2.1 and equation (4). The theorem uses the purely even grading, all natural dot powers, and the right-leg token below the dots. It asserts linearity, cyclicity on products, and vanishing on the linear span of all associative commutators. The owner clarification in input.request places the equations in the unspecialized presented category. RightTokenClosure supplies the closure in that category and the linear operations are those of its presentation. https://raw.githubusercontent.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/main/english/affine-frobenius-brauer-counterexample.pdf#page=2

The defect report applies cyclicity to the zero-member counterexample to Conjecture 4.4 and leaves a corrected basis theorem open. The selected Lemma 2.1 retains its article statement. https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md

The shared-slot Lean check used the compiled presentation checkpoint and the exact accepted RightTokenClosure signature as a section parameter because its proof is pending. [Defect report](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md).

```lean
theorem CyclicTokenClosure : ∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A]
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
```

Immediate internal dependencies: RightTokenClosure, AffineFrobeniusBrauerPresentation.

Existing repository dependencies: none.

Immediate external dependencies: MathlibSpanInclusion, PresentedCoreBubbleCyclic (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/CyclicTokenClosure.json), [proof](BrauerCounterexample/CyclicTokenClosure.lean), [compilation evidence](evidence/CyclicTokenClosure-compile.json).

## AllAlgebraAndBasisHypotheses: All algebra and basis hypotheses

Main result; compiled and axiom-checked.

### Article

Let $G=S_3$, with permutations composed right to left, and set
\[
 t=(12),\quad u=(23),\quad v=(13),\quad h=(123),\qquad a=t-u.
\]
We write the same symbol for a permutation and its standard basis element in $A=\mathbb C[G]$. Define
\[
 \tau\Bigl(\sum_{g\in G}c_g g\Bigr)=c_1,\qquad
 \Bigl(\sum_{g\in G}c_g g\Bigr)^\star=\sum_{g\in G}c_g g^{-1}.\tag{5}
\]
All elements are even. In particular (5) does not conjugate complex coefficients.


Proposition 3.1 (All algebra and basis hypotheses). The triple $(A,\tau,\star)$ is a symmetric involutive Frobenius superalgebra permitted by [1]. Valid homogeneous involution eigenbases are
\[
 B_+=\{1,u,v,a,h+h^{-1}\},\qquad B_-=\{h-h^{-1}\}.\tag{6}
\]
Moreover $a\ne0$, $a^\star=a$, and, for $x=th^{-1}$ and $y=h$,
\[
 xy=t,\qquad yx=u,\qquad a=xy-yx.\tag{7}
\]

[Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture (2 December 2026), p. 3, §3, setup (5) and Proposition 3.1 (prop:example), including (6) and (7). See p. 1, §1, for the algebra and involution conventions from [1, Definitions 2.1–2.2, pp. 4–5].](https://raw.githubusercontent.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/main/english/affine-frobenius-brauer-counterexample.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s English manuscript, p. 3, §3, Proposition 3.1 and equations (5)–(7), uses the permitted-data conventions in §1 and Samchuck-Schnarch’s Definitions 2.1–2.2. The owner’s request confirms the identity-coefficient trace, complex-linear inversion and full involution eigenspace bases. The existing S3 data indexes labels 1, 2 and 3 by 0, 1 and 2 in Fin 3, with multiplication composed right to left and grading concentrated in degree zero. The ranges of the two bases give the label sets in (6). The defect report identifies the zero member of the proposed basis in the original Conjecture 4.4 and records no defect or correction for Proposition 3.1. https://raw.githubusercontent.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/main/english/affine-frobenius-brauer-counterexample.pdf#page=3 https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md [Defect report](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md).

```lean
theorem AllAlgebraAndBasisHypotheses : let G := Equiv.Perm (Fin 3)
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
a ≠ 0 ∧ star a = a ∧ x * y = basis t ∧ y * x = basis u ∧ a = x * y - y * x
```

Immediate internal dependencies: SymmetricInvolutiveFrobeniusData, ComplexS3GroupAlgebraData, GroupBasisTraceDuality, InversionEigenspaceDescription, FiniteGroupAlgebraIdentityTrace.

Existing repository dependencies: none.

Immediate external dependencies: MathlibGroupBasis, MathlibGroupBasisProduct, MathlibGroupCoefficient, MathlibGroupRelabeling, MathlibGroupLinearMapExt, MathlibPermutationCardinality, MathlibBasisDimension, MathlibSwapConjugation, MathlibCoordinateBasis, MathlibBilinearProduct, VerifiedS3InversionEigenspaces, MathlibDirectSumTwoSubmodules, MathlibBasisLinearMapExt (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/AllAlgebraAndBasisHypotheses.json), [proof](BrauerCounterexample/AllAlgebraAndBasisHypotheses.lean), [compilation evidence](evidence/AllAlgebraAndBasisHypotheses-compile.json).

## GroupBasisTraceDuality: Trace duality of the group basis and its inverse basis

Main result; compiled and axiom-checked.

### Article

Let $G=S_3$, with permutations composed right to left, and set
\[
 t=(12),\quad u=(23),\quad v=(13),\quad h=(123),\qquad a=t-u.
\]
We write the same symbol for a permutation and its standard basis element in $A=\mathbb C[G]$. Define
\[
 \tau\Bigl(\sum_{g\in G}c_g g\Bigr)=c_1,\qquad
 \Bigl(\sum_{g\in G}c_g g\Bigr)^\star=\sum_{g\in G}c_g g^{-1}.\tag{5}
\]
All elements are even. In particular (5) does not conjugate complex coefficients.


The usual group algebra is associative, unital and six-dimensional. On its standard basis, $\tau(g^{-1}k)=\delta_{g,k}$. Thus the group basis and its inverse basis are trace dual, proving nondegeneracy. Equivalently, if $c_g\ne0$ then $\tau((\sum c_k k)g^{-1})=c_g\ne0$.

[Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture (2 December 2026), p. 3, §3, setup (5) and proof of Proposition 3.1, step 1.](https://raw.githubusercontent.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/main/english/affine-frobenius-brauer-counterexample.pdf#page=3)

### Alphabeta Math

1.1 On basis elements one has $\langle [g],[h]\rangle=\begin{cases}1,&h=g^{-1},\\ 0,&h\ne g^{-1}.\end{cases}$ Thus the matrix of the form in the basis from [F1] is a permutation matrix, so the form is nondegenerate. [F1, L1, given, algebra]

[Alphabeta Math item prop-group-algebra-in-defining-characteristic-is-a-symmetric-frobenius-algebra, Proof step 1.1. The displayed equation with g replaced by g⁻¹ and G=S3 is the article’s dual-basis equation.](https://github.com/Alphabeta-Math/alphabetamath/blob/363e86f797eea4a7200d9ba311d75b4099d494e4/items/prop-group-algebra-in-defining-characteristic-is-a-symmetric-frobenius-algebra.md#L43)

### Lean statement

Translation source: article. The endpoint is §3 of Ian Xiao’s A zero bubble in the affine Frobenius–Brauer basis conjecture, equation (5) and the trace-duality result in Proposition 3.1. The owner identifies the new English manuscript as authoritative and specifies the identity-coefficient trace and complex-linear inversion on the purely even group algebra. The statement uses the standard basis and trace from ComplexS3GroupAlgebraData, which also fixes the right-to-left permutation convention and the grading. The literature report’s confirmed defect concerns the proposed basis in Definition 4.3 and Conjecture 4.4 of the original Samchuck-Schnarch article. It records no defect or correction for this trace-duality endpoint. https://raw.githubusercontent.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/main/english/affine-frobenius-brauer-counterexample.pdf#page=3 https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md [Defect report](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md).

```lean
theorem GroupBasisTraceDuality : let G := Equiv.Perm (Fin 3)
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
    trace (z * basis g⁻¹) ≠ 0)
```

Immediate internal dependencies: ComplexS3GroupAlgebraData, FiniteGroupAlgebraIdentityTrace.

Existing repository dependencies: none.

Immediate external dependencies: MathlibGroupBasis, MathlibGroupBasisProduct, MathlibGroupCoefficient, MathlibInverseCoefficientRecovery, MathlibPermutationCardinality, MathlibBasisDimension (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/GroupBasisTraceDuality.json), [proof](BrauerCounterexample/GroupBasisTraceDuality.lean), [compilation evidence](evidence/GroupBasisTraceDuality-compile.json).

## InversionEigenspaceDescription: Explicit description of the inversion eigenspaces

Main result; compiled and axiom-checked.

### Article

Let $G=S_3$, with permutations composed right to left, and set
\[
 t=(12),\quad u=(23),\quad v=(13),\quad h=(123),\qquad a=t-u.
\]
We write the same symbol for a permutation and its standard basis element in $A=\mathbb C[G]$. Define
\[
 \tau\Bigl(\sum_{g\in G}c_g g\Bigr)=c_1,\qquad
 \Bigl(\sum_{g\in G}c_g g\Bigr)^\star=\sum_{g\in G}c_g g^{-1}.\tag{5}
\]
All elements are even. In particular (5) does not conjugate complex coefficients.


The basis elements $1,t,u,v$ are fixed by inversion, whereas $h$ and $h^{-1}$ are exchanged. Hence an arbitrary element is fixed precisely when its coefficients at $h,h^{-1}$ agree. It is negated precisely when its other four coefficients vanish and those two coefficients are opposite. Since $2$ is invertible in $\mathbb C$, this proves
\[
 E_+=\operatorname{span}\{1,t,u,v,h+h^{-1}\},\qquad
 E_-=\mathbb C(h-h^{-1}).
\]

[Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture (2 December 2026), p. 3, §3, setup (5) and proof of Proposition 3.1, step 3, before the change of positive basis in (6).](https://raw.githubusercontent.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/main/english/affine-frobenius-brauer-counterexample.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s manuscript, p. 3, §3, equation (5) and Proposition 3.1, step 3 before the change of basis in (6). ComplexS3GroupAlgebraData supplies the right-to-left permutation convention, the pure-even grading, and the owner-specified identity-coefficient trace and complex-linear inversion. The defect report’s finding concerns the printed Conjecture 4.4 and leaves a corrected basis theorem open. [Defect report](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md).

```lean
theorem InversionEigenspaceDescription : let data := _root_.ComplexS3GroupAlgebraData
let t := data.1.1
let u := data.1.2.1
let v := data.1.2.2.1
let h := data.1.2.2.2
let basis := data.2.1
let star := LinearEquiv.toLinearMap data.2.2.2.2.1.1
Module.End.eigenspace star (1 : Complex) =
  Submodule.span Complex {basis 1, basis t, basis u, basis v, basis h + basis (h⁻¹)} ∧
Module.End.eigenspace star (-1 : Complex) =
  Submodule.span Complex {basis h - basis (h⁻¹)}
```

Immediate internal dependencies: ComplexS3GroupAlgebraData.

Existing repository dependencies: none.

Immediate external dependencies: MathlibGroupBasis, MathlibGroupCoefficient, MathlibGroupRelabeling, MathlibPermutationCardinality, VerifiedS3InversionEigenspaces (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/InversionEigenspaceDescription.json), [proof](BrauerCounterexample/InversionEigenspaceDescription.lean), [compilation evidence](evidence/InversionEigenspaceDescription-compile.json).

## RefutationOfThePrintedUniversalConjecture: Refutation of the printed universal conjecture

Main result; compiled and axiom-checked.

### Article

We use the published revision of [1], arXiv:2403.09103v2, 18 September 2025. Its conventions are a field $\Bbbk$ of characteristic different from two and a finite-dimensional associative unital superalgebra $A$ with an even functional $\tau:A\to\Bbbk$. The pairing $(a,b)\mapsto\tau(ab)$ is nondegenerate and satisfies $\tau(ab)=(-1)^{\bar a\bar b}\tau(ba)$ on homogeneous elements. An involution is an even $\Bbbk$-linear map $\star$ with
\[
 (a^\star)^\star=a,\qquad (ab)^\star=(-1)^{\bar a\bar b}b^\star a^\star,\qquad \tau(a^\star)=\tau(a).
\]
These are Definitions 2.1–2.2 of [1, pp. 4–5]. In particular commutativity of $A$ is not a hypothesis.

Let $E_\pm=\{a:a^\star=\pm a\}$ and fix homogeneous bases $B_\pm$ of these spaces. The category $\mathcal{AB}(A,\star)$ is the unspecialized, strict $\Bbbk$-linear monoidal supercategory of [1, Definitions 3.1 and 3.7, pp. 8 and 11]. It has one generating object $I$, even cup and cap, a crossing, a linear family of tokens $\theta_a:I\to I$, and an even affine dot $z:I\to I$. We impose no bubble specialization parameter $d$ and do not pass to an incarnation functor.

The proposed normal forms start with one representative of each Brauer matching. The representative has no closed components, tokens or dots; each string has at most one critical point, no self-intersection, and crosses another string at most once. Each open string is then decorated with one token from $B_+\cup B_-$ and a nonnegative number of affine dots, at the endpoint prescribed in [1, Definition 4.3, pp. 20–21]. A bubble chain is added on the right. Its constituent bubbles have an even number of dots and a token from $B_+$, or an odd number of dots and a token from $B_-$. Zero dots are allowed. Dots lie just above their token; tokens near the same boundary are at the same height; bubbles lie between any cups and caps of the underlying matching.

Conjecture 4.4 of [1, p. 21]. For all the permitted data above and all $r,s\in\mathbb N$, the resulting set $D^{\bullet\circ}(r,s)$ is a $\Bbbk$-basis of $\operatorname{Hom}_{\mathcal{AB}(A,\star)}(I^{\otimes r},I^{\otimes s})$.

In $\mathcal{AB}(\mathbb C[S_3],\star)$ choose the bases (6) and put $b=\beta_0(a)$. The claimed basis allows this bubble: its label $a$ is in $B_+$ and its number of affine dots is the even integer zero.


Theorem 4.1 (Refutation of the printed universal conjecture). For the permitted data (5)–(6),
\[
 0\in D^{\bullet\circ}(1,1).
\]
Thus $D^{\bullet\circ}(1,1)$ is not linearly independent and is not a basis of $\operatorname{Hom}_{\mathcal{AB}(\mathbb C[S_3],\star)}(I,I)$. In particular Conjecture 4.4 of [1], with its full stated universal scope, is false.

[Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture (2 December 2026), p. 3, §4, Theorem 4.1 (thm:counterexample), with proof on p. 4, data (5)–(6) on p. 3, and conjecture and conventions on pp. 1–2, §1. Source [1] is S. Samchuck-Schnarch, Affine Frobenius Brauer categories, arXiv:2403.09103v2, pp. 20–21 (Definition 4.3) and p. 21 (Conjecture 4.4), https://arxiv.org/pdf/2403.09103v2#page=21.](https://raw.githubusercontent.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/main/english/affine-frobenius-brauer-counterexample.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. UNACCEPTED DEPENDENT TYPE CORRECTION FOR ORDINARY NATIVE REVIEWS AFTER THE GIVEN-FAMILY D CORRECTION. Source and source selection are unchanged: Ian Xiao English manuscript §4 Theorem4.1 and its full-source refutation, data/ranges (5)–(6), and §1 original universal basis assertion; original arXiv:2403.09103v2 pp.20–21 fixes complete representative choices before Definition4.3. Preserve the Type0 smallUniverseInstance label and all permitted field/algebra/Frobenius/trace/star/grading/full homogeneous basis/boundary quantifiers. The universal component additionally quantifies every supplied certified complete representative family, using the exact proposed D domain via a local transparent argument-type extractor. The concrete existential retains the same actual complex S3 algebra, trace/involution/grading identities, full positive and negative basis ranges and all prior zero/nonindependence/nonbasis conclusions; it now also requires an actual certified complete (1,1) representative family producing those conclusions. That existential is an obligation to construct a family, not an implication assuming a family exists, and cannot be discharged by an empty choice domain. The local empty-word family for the two-endpoint matching suffices; no all-boundary matching algorithm or global existsBand is introduced. The same family is passed to the actual D constructor throughout. Source quotient, fixed Multiset.toList ordering, multiplicities and set-valued basis predicate remain unchanged; no scalar shadow, representation model, vanishing or faithfulness is assumed. The stronger allchoices ThroughString result can be instantiated after constructing this actual family. This is an uncompiled theorem type with value null, not proof evidence or native acceptance. https://arxiv.org/pdf/2403.09103v2#page=21 https://raw.githubusercontent.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/main/english/affine-frobenius-brauer-counterexample.pdf#page=3 [Defect report](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md).

```lean
theorem RefutationOfThePrintedUniversalConjecture : let representativeFamilyType {I : Type} {Output : I → Type}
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
¬ smallUniverseInstance
```

Immediate internal dependencies: AllAlgebraAndBasisHypotheses, DecoratedThroughStringWithZeroBubble, DecoratedBrauerMatchingSet, ComplexS3GroupAlgebraData, AffineFrobeniusBrauerPresentation.

Existing repository dependencies: none.

Immediate external dependencies: MathlibZeroPrecludesSetIndependence, CheckedZeroInDecoratedSet (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RefutationOfThePrintedUniversalConjecture.json), [proof](BrauerCounterexample/RefutationOfThePrintedUniversalConjecture.lean), [compilation evidence](evidence/RefutationOfThePrintedUniversalConjecture-compile.json).

## AdmissibleUndottedBubbleVanishes: Internal vanishing of the admissible undotted bubble

Main result; compiled and axiom-checked.

### Article

In $\mathcal{AB}(\mathbb C[S_3],\star)$ choose the bases (6) and put $b=\beta_0(a)$. The claimed basis allows this bubble: its label $a$ is in $B_+$ and its number of affine dots is the even integer zero.


By Proposition 3.1, $a=xy-yx$ for two even group-algebra elements. Lemma 2.1 therefore gives the internal identity $b=\beta_0(xy)-\beta_0(yx)=0$.

[Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture (2 December 2026), pp. 3–4, §4, setup before Theorem 4.1 and proof step 1. Closure is (4) on p. 2, and the label and basis data are (5)–(7) on p. 3.](https://raw.githubusercontent.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/main/english/affine-frobenius-brauer-counterexample.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao’s English manuscript, §4, setup and Theorem 4.1 proof step 1, with the closure in (4) and the concrete data and bases in (5)–(7). AllAlgebraAndBasisHypotheses supplies the permitted Frobenius data and the full specified eigenbases, whose labels are homogeneous in the purely even grading. The positive-basis label and even dot count give the admissibility conditions in Definition 4.3. The owner clarification in input.request places the equality in the unspecialized presented category. Its monoidal unit has boundary (0, 0), and the zero is the zero morphism at that boundary. https://raw.githubusercontent.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/main/english/affine-frobenius-brauer-counterexample.pdf#page=4 https://arxiv.org/pdf/2403.09103v2#page=20

The checked defect report identifies an admissible two-dot zero member for the original Conjecture 4.4 and leaves a corrected basis theorem open. The report records no defect or replacement for the selected undotted identity. https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md

The endpoint type elaborated successfully through the shared compilation slot using the compiled presentation checkpoint and the exact accepted RightTokenClosure signature as a parameter because its defining proof is pending. [Defect report](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md).

```lean
theorem AdmissibleUndottedBubbleVanishes : let bubbleVanishes (K : Type) (A : Type) [Field K] [Ring A] [Algebra K A]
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
```

Immediate internal dependencies: AllAlgebraAndBasisHypotheses, CyclicTokenClosure, RightTokenClosure, ComplexS3GroupAlgebraData.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/AdmissibleUndottedBubbleVanishes.json), [proof](BrauerCounterexample/AdmissibleUndottedBubbleVanishes.lean), [compilation evidence](evidence/AdmissibleUndottedBubbleVanishes-compile.json).

## DecoratedThroughStringWithZeroBubble: Admitted decorated through-string with a zero bubble

Main result; compiled and axiom-checked.

### Article

In $\mathcal{AB}(\mathbb C[S_3],\star)$ choose the bases (6) and put $b=\beta_0(a)$. The claimed basis allows this bubble: its label $a$ is in $B_+$ and its number of affine dots is the even integer zero.


Choose the vertical representative of the $(1,1)$ matching. Decorate its through-string near the bottom with the allowed token $1\in B_+$ and zero affine dots. Add the single admissible bubble $b$ to its right. There are no crossings, cups or caps in the underlying matching, so all its endpoint and vertical-position conditions are satisfied. A singleton bubble chain has no ordering issue. This is one of the morphisms admitted by Definition 4.3.

By $\theta_1=\operatorname{id}_I$ the resulting morphism is $f=\operatorname{id}_I\otimes b$. Tensor product is bilinear, so step 1 implies $f=\operatorname{id}_I\otimes0=0$.

[Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture (2 December 2026), pp. 3–4, §4, setup and proof of Theorem 4.1, steps 2–3. The diagram on p. 4 displays the equality in Hom(I,I). The admission conditions are [1, Definition 4.3, pp. 20–21], https://arxiv.org/pdf/2403.09103v2#page=20.](https://raw.githubusercontent.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/main/english/affine-frobenius-brauer-counterexample.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. UNACCEPTED DEPENDENT TYPE CORRECTION FOR ORDINARY NATIVE REVIEWS AFTER THE GIVEN-FAMILY D CORRECTION. Source and source selection are unchanged: Ian Xiao English manuscript §4 Theorem4.1 proof steps2–3, with actual data/ranges (5)–(6) and closure (4); original arXiv:2403.09103v2 pp.20–21 fixes representative choices before Definition4.3. The generic witnessStatement retains the same F/degree-zero/pure-even/full basis data, the same concrete outer F/trace/star/grading equalities and exact basis ranges, and the original unit-label and a-label existence conclusions outside the new family quantifier. Its final result now holds for every supplied certified complete (1,1) representative family. A local transparent representativeFamilyType extracts only the first argument type of the actual proposed D constructor; it adds no geometry alias, theorem assumption or model. The chosen family is passed directly to D. Renderer/set projections and the actual tensor/bubble zero, bare-diagram and membership conclusions are unchanged. The new last D certificate supplies chosen=given if proof transport is needed; the earlier atBand membership certificate now has its final .1 projection. No zero relation, faithfulness or desired geometry is assumed beyond the exact certified source input. This draft has value null and has not been compiled or accepted. No native proof credit is granted. https://arxiv.org/pdf/2403.09103v2#page=20 https://raw.githubusercontent.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/main/english/affine-frobenius-brauer-counterexample.pdf#page=4 [Defect report](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md).

```lean
theorem DecoratedThroughStringWithZeroBubble : let representativeFamilyType {I : Type} {Output : I → Type}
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
```

Immediate internal dependencies: AllAlgebraAndBasisHypotheses, AdmissibleUndottedBubbleVanishes, DecoratedBrauerMatchingSet, RightTokenClosure, ComplexS3GroupAlgebraData, AffineFrobeniusBrauerPresentation, CyclicTokenClosure.

Existing repository dependencies: none.

Immediate external dependencies: VerifiedSourceThroughRenderer (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/DecoratedThroughStringWithZeroBubble.json), [proof](BrauerCounterexample/DecoratedThroughStringWithZeroBubble.lean), [compilation evidence](evidence/DecoratedThroughStringWithZeroBubble-compile.json).

## RegularInductionGroupDotAndInverseBend: Finite linear group-dot action and inverse-bend label

Main result; compiled and axiom-checked.

### Article

On a regular induction strand $\mathsf I^{G,1}_{\overline1}$, every $g\in G$ is eligible, because the source group is trivial. A dot with the finite label $a=t-u$ acts on $\mathbb C[G]$ by $z\mapsto za$. Its inverse-bend label replaces each supported group element by its inverse, preserving the complex coefficients. This is precisely the linear involution in (5).

The left drawing is an oriented induction bimodule with a finite eligible linear group label. The right drawing is the target category’s generating token. They are different typed constructions. We use no comparison functor or faithfulness assertion between them.

[Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture (2 December 2026), p. 4, §5, opening paragraph and paragraph after the two drawings. The group labels and involution are defined on p. 3, §3, (5). Attribution in §5 is to Xiao’s group-bimodule calculus [2].](https://raw.githubusercontent.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/main/english/affine-frobenius-brauer-counterexample.pdf#page=4)

### Alphabeta Math

For an eligible linear label, put
\[
z=\sum_{d\in S}c_d d,\qquad z^\vee=\sum_{d\in S}c_d d^{-1},\qquad
S\subseteq G\cap\alpha C_U(H)\beta^{-1}\text{ finite}.
\]
Then $z^\vee$ is eligible for the reversed pair of labels. This operation is complex-linear: it neither conjugates coefficients nor takes the multiplicative inverse of $z$. Write $r_z(x)=xz$ and $\ell_z(x)=zx$.

[Ian Xiao, Bimodule String Diagrams and the Generalized Mackey Decomposition, §3.1, paragraph immediately before Proposition 3.1, with §1.2 Linear dot labels. The manuscript instance sets H=1 and α=β=1.](https://getcurious.cc/articles/math-bimodule-string-diagrams#sec:cup-cap-dots)

### Lean statement

Translation source: article. The English manuscript states this regular induction strand endpoint in §5, p. 4, using equation (5) in §3, p. 3. The checked literature defect report concerns the zero member admitted by Definition 4.3 and the resulting failure of Conjecture 4.4. It records no defect or replacement statement for this endpoint. The owner request specifies complex-linear inversion and the use of the oriented group-bimodule calculus here. The Lean statement uses the owner’s eligible dots, upward drawing evaluation, and termwise inverse relabeling, with the top subgroup reindexed to S₃. The evaluated drawing belongs to the induction bimodule. The target Brauer token belongs to the presented category described separately in the manuscript. https://raw.githubusercontent.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/5c9b16a774da4c99a5cc34b7aa69845ccbd6bd89/english/affine-frobenius-brauer-counterexample.pdf#page=4 https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/MackeyDiagrams/DotLabels.lean#L12-L79 [Defect report](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md).

```lean
theorem RegularInductionGroupDotAndInverseBend : let G := Equiv.Perm (Fin 3)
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
      MonoidAlgebra.coeff (star (MonoidAlgebra.ofCoeff (coords c))))
```

Immediate internal dependencies: ComplexS3GroupAlgebraData.

Existing repository dependencies: none.

Immediate external dependencies: OwnerConjugationEmbedding, OwnerEligibleGroupDot, OwnerInverseDot, OwnerFiniteLinearDot, OwnerLinearDotDrawingAction, OwnerFiniteCupCapSlides, MathlibFinsuppPushforward, MathlibGroupBasisProduct, MathlibGroupCoordinateEquivalence, MathlibTopSubgroup, MathlibGroupAlgebraReindexing, MathlibFiniteGroupIndex, OwnerUpDrawingEvaluation, OwnerLinearUpDotExpansion, OwnerFreeLiftSingleton, OwnerGroupDotRightMultiplication, MathlibFinsuppInverseReindexing (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RegularInductionGroupDotAndInverseBend.json), [proof](BrauerCounterexample/RegularInductionGroupDotAndInverseBend.lean), [compilation evidence](evidence/RegularInductionGroupDotAndInverseBend-compile.json).

## TokenClosureFactorsThroughCommutatorQuotient: Closure factors through the commutator quotient

Main result; compiled and axiom-checked.

### Article

For this section suppose $A$ is purely even. Write $\eta:\mathbf{1}\to I\otimes I$ for the cup and $\epsilon:I\otimes I\to\mathbf{1}$ for the cap; composition is read right to left.

For $n\in\mathbb N$ define the actual right-token closure
\[
 \beta_n(a)=\epsilon(1\otimes z^n\theta_a)\eta\ \in\operatorname{End}_{\mathcal{AB}(A,\star)}(\mathbf{1}).\tag{4}
\]
The dot power is above the token.


Closed token labels are subject to commutator relations: already Lemma 2.1 factors closure through the vector-space quotient $A/[A,A]$ in the purely even case.

[Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture (2 December 2026), p. 5, §6, opening sentence, with the closure convention and (4) from p. 2, §2.](https://raw.githubusercontent.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/main/english/affine-frobenius-brauer-counterexample.pdf#page=5)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Ian Xiao, A zero bubble in the affine Frobenius–Brauer basis conjecture, p. 5, §6, opening sentence, with p. 2, §2, equation (4) and Lemma 2.1. For every natural dot power in the purely even case, the statement gives a unique linear descent through the vector-space quotient by the span of associative commutators. RightTokenClosure implements right-to-left composition with the token below the dot power on the right leg, including zero dots in degree zero. The linearity equation uses the addition and scalar action on the unit endomorphisms of AffineFrobeniusBrauerPresentation. The owner clarification in input.request requires the unspecialized presented category as codomain, consistent with the manuscript. https://raw.githubusercontent.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/main/english/affine-frobenius-brauer-counterexample.pdf#page=5

The defect report confirms a defect in the printed Conjecture 4.4 and leaves a corrected cocenter-based basis theorem open. It records no defect or correction for this factorization statement. https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md

The shared-slot Lean check used the retained compiled presentation and the exact accepted RightTokenClosure signature as a local parameter because its proof is pending. The declaration checked here is the endpoint type. [Defect report](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/blob/main/docs/literature-errors.md).

```lean
theorem TokenClosureFactorsThroughCommutatorQuotient : ∀ (K : Type*) (A : Type*) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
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
```

Immediate internal dependencies: CyclicTokenClosure, RightTokenClosure, AffineFrobeniusBrauerPresentation.

Existing repository dependencies: none.

Immediate external dependencies: MathlibQuotientLift, MathlibQuotientProjectionSurjectivity, MathlibAddGroupOfRightAxioms, MathlibModuleOfMinimalAxioms (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/TokenClosureFactorsThroughCommutatorQuotient.json), [proof](BrauerCounterexample/TokenClosureFactorsThroughCommutatorQuotient.lean), [compilation evidence](evidence/TokenClosureFactorsThroughCommutatorQuotient-compile.json).
