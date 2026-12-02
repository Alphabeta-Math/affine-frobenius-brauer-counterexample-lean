import BrauerCounterexample.SymmetricInvolutiveFrobeniusData
import BrauerCounterexample.ComplexS3GroupAlgebraData
import BrauerCounterexample.GroupBasisTraceDuality
import BrauerCounterexample.InversionEigenspaceDescription
import BrauerCounterexample.FiniteGroupAlgebraIdentityTrace



namespace S3AlgebraBasis

open scoped BigOperators
open S3Eigenspaces

noncomputable section

set_option maxHeartbeats 2000000 in
private abbrev trace : A →ₗ[Complex] Complex := data.2.2.2.1.1
set_option maxHeartbeats 2000000 in
private abbrev grading : ZMod 2 → Submodule Complex A := data.2.2.2.2.2.1
set_option maxHeartbeats 2000000 in
private abbrev a : A := data.2.2.1.1
set_option maxHeartbeats 2000000 in
private abbrev Eplus := Module.End.eigenspace star (1 : Complex)
set_option maxHeartbeats 2000000 in
private abbrev Eminus := Module.End.eigenspace star (-1 : Complex)

set_option maxHeartbeats 2000000 in
private theorem a_eq : a = basis t - basis u := data.2.2.1.2

set_option maxHeartbeats 2000000 in
private theorem grade_cases : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide

set_option maxHeartbeats 2000000 in
private theorem grading_zero : grading 0 = ⊤ := data.2.2.2.2.2.2.1
set_option maxHeartbeats 2000000 in
private theorem grading_one : grading 1 = ⊥ := data.2.2.2.2.2.2.2

set_option maxHeartbeats 2000000 in
private theorem even_mem (z : A) : z ∈ grading 0 := by
  rw [grading_zero]
  exact Submodule.mem_top

set_option maxHeartbeats 2000000 in
private theorem odd_zero {z : A} (hz : z ∈ grading 1) : z = 0 := by
  rwa [grading_one, Submodule.mem_bot] at hz

set_option maxHeartbeats 2000000 in
private theorem gradedAlgebra : SetLike.GradedMonoid grading where
  one_mem := even_mem 1
  mul_mem {i j b c} hb hc := by
    rcases grade_cases i with rfl | rfl
    · rcases grade_cases j with rfl | rfl
      · rw [zero_add]
        exact even_mem _
      · rw [odd_zero hc, mul_zero]
        exact Submodule.zero_mem _
    · rw [odd_zero hb, zero_mul]
      exact Submodule.zero_mem _

set_option maxHeartbeats 2000000 in
private theorem gradingInternal : DirectSum.IsInternal grading := by
  have covers : (Set.univ : Set (ZMod 2)) = {0, 1} := by
    ext i
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
    exact grade_cases i
  apply (DirectSum.isInternal_submodule_iff_isCompl grading (by decide) covers).mpr
  rw [grading_zero, grading_one]
  exact isCompl_top_bot

set_option maxHeartbeats 2000000 in
private theorem basis_mul (g k : G) : basis g * basis k = basis (g * k) := by
  change MonoidAlgebra.single g (1 : Complex) * MonoidAlgebra.single k 1 =
    MonoidAlgebra.single (g * k) 1
  rw [MonoidAlgebra.single_mul_single, one_mul]

-- Proposition 3.1, step 2. Extend the inverse-product rule from pairs of
-- basis vectors by applying basis extensionality in each linear argument.
set_option maxHeartbeats 2000000 in
private theorem star_mul (b c : A) : star (b * c) = star c * star b := by
  let lhs := (LinearMap.mul Complex A).compr₂ star
  let rhs := (LinearMap.mul Complex A).flip.compl₁₂ star star
  have eq_maps : lhs = rhs := by
    apply basis.ext
    intro g
    apply basis.ext
    intro k
    change star (basis g * basis k) = star (basis k) * star (basis g)
    simp only [basis_mul, star_basis, mul_inv_rev]
  exact LinearMap.congr_fun (LinearMap.congr_fun eq_maps b) c

set_option maxHeartbeats 2000000 in
theorem permitted :
    ∃ frobenius : SymmetricInvolutiveFrobeniusData Complex A,
      frobenius.1 = grading ∧ frobenius.2.1 = trace ∧ frobenius.2.2.1 = star := by
  -- Steps 1 and 2 use the registered finite group pairing and the
  -- concrete inverse trace-duality result with the very same trace.
  have finiteTrace := FiniteGroupAlgebraIdentityTrace Complex G
  have nondegenerate :
      LinearMap.Nondegenerate ((LinearMap.mul Complex A).compr₂ trace) :=
    GroupBasisTraceDuality.2.2.2.2.1
  have trace_swap (b c : A) : trace (b * c) = trace (c * b) :=
    finiteTrace.2.2.1.eq b c
  have trace_coeff (z : A) : trace z = coeff z 1 := data.2.2.2.1.2 z
  have star_involutive : Function.Involutive (fun z : A => star z) := by
    intro z
    ext g
    change coeff (star (star z)) g = coeff z g
    rw [star_coeff, star_coeff, inv_inv]
  have star_trace (z : A) : trace (star z) = trace z := by
    simp only [trace_coeff, star_coeff, inv_one]
  refine ⟨⟨grading, trace, ⟨star, two_ne_zero, finiteTrace.1, gradingInternal, gradedAlgebra,
    ?_, nondegenerate, ?_, ?_, star_involutive, ?_, star_trace⟩⟩, rfl, rfl, rfl⟩
  · intro z hz
    rw [odd_zero hz, map_zero]
  · intro i j b c hb hc
    rcases grade_cases i with rfl | rfl <;> rcases grade_cases j with rfl | rfl
    · simpa using trace_swap b c
    · simp [odd_zero hc]
    · simp [odd_zero hb]
    · simp [odd_zero hb]
  · intro i z hz
    rcases grade_cases i with rfl | rfl
    · exact even_mem _
    · rw [odd_zero hz, map_zero]
      exact Submodule.zero_mem _
  · intro i j b c hb hc
    rcases grade_cases i with rfl | rfl <;> rcases grade_cases j with rfl | rfl
    · simpa using star_mul b c
    · simp [odd_zero hc]
    · simp [odd_zero hb]
    · simp [odd_zero hb]

-- The two identities below state that the displayed coordinates are inverse
-- to reconstruction and read the Kronecker delta on each selected label.
set_option maxHeartbeats 2000000 in
private theorem basisOfCoordinates {ι M : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module Complex M] (labels : ι → M)
    (read : M →ₗ[Complex] (ι → Complex))
    (reconstructs : ∀ z, (∑ i, read z i • labels i) = z)
    (delta : ∀ i, read (labels i) = Pi.single i 1) :
    ∃ b : Module.Basis ι Complex M, (b : ι → M) = labels := by
  let reconstruct (c : ι → Complex) : M := ∑ i, c i • labels i
  have left : Function.LeftInverse reconstruct read := reconstructs
  have right : Function.RightInverse reconstruct read := by
    intro c
    ext j
    change read (∑ i, c i • labels i) j = c j
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, delta, Pi.single_apply]
    rw [Fintype.sum_eq_single j]
    · simp
    · intro i hij
      rw [if_neg (Ne.symm hij), smul_zero]
  let coordinates := LinearEquiv.ofBijective read ⟨left.injective, right.surjective⟩
  refine ⟨Module.Basis.ofEquivFun coordinates, ?_⟩
  rw [Module.Basis.coe_ofEquivFun]
  funext i
  apply coordinates.injective
  rw [LinearEquiv.apply_symm_apply]
  exact (delta i).symm

set_option maxHeartbeats 2000000 in
private def coefficient (g : G) : A →ₗ[Complex] Complex :=
  (Finsupp.lapply (R := Complex) g).comp (MonoidAlgebra.coeffLinearEquiv Complex).toLinearMap

set_option maxHeartbeats 2000000 in
private theorem coefficient_apply (g : G) (z : A) : coefficient g z = coeff z g := rfl

set_option maxHeartbeats 2000000 in
private def plusLabels : Fin 5 → A := ![basis 1, basis u, basis v, a, basis h + basis h⁻¹]
set_option maxHeartbeats 2000000 in
private def minusLabels : Fin 1 → A := ![basis h - basis h⁻¹]

set_option maxHeartbeats 2000000 in
private theorem plusLabels_mem (i : Fin 5) : plusLabels i ∈ Eplus := by
  -- Use the already checked span for the unchanged generators. For a,
  -- use the difference of the two generating transpositions.
  have hspan : Eplus =
      Submodule.span Complex {basis 1, basis t, basis u, basis v, basis h + basis h⁻¹} :=
    InversionEigenspaceDescription.1
  have ht : basis t ∈ Eplus := by
    rw [hspan]
    exact Submodule.subset_span (by simp)
  have hu : basis u ∈ Eplus := by
    rw [hspan]
    exact Submodule.subset_span (by simp)
  rw [hspan]
  fin_cases i
  · exact Submodule.subset_span (by simp [plusLabels])
  · exact Submodule.subset_span (by simp [plusLabels])
  · exact Submodule.subset_span (by simp [plusLabels])
  · rw [← hspan]
    change a ∈ Eplus
    rw [a_eq]
    exact sub_mem ht hu
  · exact Submodule.subset_span (by simp [plusLabels])

set_option maxHeartbeats 2000000 in
private theorem minusLabels_mem (i : Fin 1) : minusLabels i ∈ Eminus := by
  have hspan : Eminus = Submodule.span Complex {basis h - basis h⁻¹} :=
    InversionEigenspaceDescription.2
  rw [hspan]
  fin_cases i
  exact Submodule.subset_span (by simp [minusLabels])

set_option maxHeartbeats 2000000 in
private def plusVectors (i : Fin 5) : Eplus := ⟨plusLabels i, plusLabels_mem i⟩
set_option maxHeartbeats 2000000 in
private def minusVectors (i : Fin 1) : Eminus := ⟨minusLabels i, minusLabels_mem i⟩

set_option maxHeartbeats 2000000 in
private def plusRead : Eplus →ₗ[Complex] (Fin 5 → Complex) :=
  LinearMap.pi fun i =>
    (![coefficient 1, coefficient u + coefficient t, coefficient v, coefficient t,
      coefficient h] i).comp Eplus.subtype

set_option maxHeartbeats 2000000 in
private def minusRead : Eminus →ₗ[Complex] (Fin 1 → Complex) :=
  LinearMap.pi fun _ => (coefficient h).comp Eminus.subtype

set_option maxHeartbeats 2000000 in
private theorem plusRead_apply (z : Eplus) (i : Fin 5) :
    plusRead z i = ![coeff z 1, coeff z u + coeff z t, coeff z v, coeff z t, coeff z h] i := by
  fin_cases i <;> rfl

set_option maxHeartbeats 2000000 in
private theorem minusRead_apply (z : Eminus) (i : Fin 1) : minusRead z i = coeff z h := rfl

set_option maxHeartbeats 2000000 in
private theorem coeff_add (b c : A) (g : G) : coeff (b + c) g = coeff b g + coeff c g :=
  (coefficient g).map_add b c

set_option maxHeartbeats 2000000 in
private theorem coeff_sub (b c : A) (g : G) : coeff (b - c) g = coeff b g - coeff c g :=
  (coefficient g).map_sub b c

set_option maxHeartbeats 2000000 in
private theorem regroup (b₁ bₜ bᵤ bᵥ bₕ : A) (c₁ cₜ cᵤ cᵥ cₕ : Complex) :
    c₁ • b₁ + ((cᵤ + cₜ) • bᵤ + (cᵥ • bᵥ + (cₜ • (bₜ - bᵤ) + cₕ • bₕ))) =
      c₁ • b₁ + cₜ • bₜ + cᵤ • bᵤ + cᵥ • bᵥ + cₕ • bₕ := by
  rw [add_smul, smul_sub]
  abel

set_option maxHeartbeats 2000000 in
private theorem plus_reconstructs (z : Eplus) :
    (∑ i, plusRead z i • plusVectors i) = z := by
  apply Subtype.ext
  have fixed : star (z : A) = (z : A) := by
    simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp z.property
  have expansion := fixed_expansion fixed
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Submodule.coe_add, Submodule.coe_smul, plusRead_apply]
  change coeff z 1 • basis 1 + ((coeff z u + coeff z t) • basis u +
    (coeff z v • basis v + (coeff z t • a + coeff z h • (basis h + basis h⁻¹)))) = ↑z
  -- Coordinates implement the manuscript's t = a + u change of basis.
  rw [a_eq]
  exact (regroup _ _ _ _ _ _ _ _ _ _).trans expansion.symm

set_option maxHeartbeats 2000000 in
private theorem minus_reconstructs (z : Eminus) :
    (∑ i, minusRead z i • minusVectors i) = z := by
  apply Subtype.ext
  have negated : star (z : A) = -(z : A) := by
    simpa only [neg_one_smul] using Module.End.mem_eigenspace_iff.mp z.property
  rw [Fin.sum_univ_one, minusRead_apply, Submodule.coe_smul]
  exact (neg_expansion negated).symm

-- In the checked enumeration the six labels are distinct by injectivity.
-- Thus the finite coordinate matrix reduces to Kronecker deltas on Fin 6.
set_option maxHeartbeats 2000000 in
private theorem enumerated_coeff (i j : Fin 6) :
    coeff (basis (enumerate i)) (enumerate j) = if i = j then 1 else 0 := by
  have label_eq : enumerate i = enumerate j ↔ i = j :=
    enumerateEquiv.injective.eq_iff
  simp only [basis_coeff, label_eq]

set_option maxHeartbeats 2000000 in
private theorem plus_delta (i : Fin 5) : plusRead (plusVectors i) = Pi.single i 1 := by
  funext j
  rw [plusRead_apply, Pi.single_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [plusVectors, plusLabels, a_eq, show h⁻¹ = enumerate 5 from rfl] <;>
    simp +decide [coeff_add, coeff_sub, enumerated_coeff, show (1 : G) = enumerate 0 from rfl,
      show t = enumerate 1 from rfl, show u = enumerate 2 from rfl, show v = enumerate 3 from rfl,
      show h = enumerate 4 from rfl]

set_option maxHeartbeats 2000000 in
private theorem minus_delta (i : Fin 1) : minusRead (minusVectors i) = Pi.single i 1 := by
  funext j
  rw [minusRead_apply, Pi.single_apply]
  fin_cases i
  fin_cases j
  simp only [minusVectors, minusLabels, show h⁻¹ = enumerate 5 from rfl]
  simp +decide [coeff_sub, enumerated_coeff, show h = enumerate 4 from rfl]

set_option maxHeartbeats 2000000 in
theorem eigenbases :
    ∃ (positive : Module.Basis (Fin 5) Complex Eplus)
      (negative : Module.Basis (Fin 1) Complex Eminus),
      Set.range (fun i => (positive i : A)) = {basis 1, basis u, basis v, a, basis h + basis h⁻¹} ∧
      Set.range (fun i => (negative i : A)) = {basis h - basis h⁻¹} ∧
      (∀ i, (positive i : A) ∈ grading 0) ∧
      (∀ i, (negative i : A) ∈ grading 0) := by
  -- Step 3. Construct bases of the full eigenspace subtypes from the two
  -- coordinate inverses, with the selected order for the labels in (6).
  obtain ⟨positive, hpos⟩ := basisOfCoordinates plusVectors plusRead plus_reconstructs plus_delta
  obtain ⟨negative, hneg⟩ := basisOfCoordinates minusVectors minusRead minus_reconstructs minus_delta
  refine ⟨positive, negative, ?_, ?_, fun _ => even_mem _, fun _ => even_mem _⟩
  · change Set.range (fun i => (((positive : Fin 5 → Eplus) i) : A)) = _
    rw [hpos]
    change Set.range plusLabels = _
    simp only [plusLabels, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  · change Set.range (fun i => (((negative : Fin 1 → Eminus) i) : A)) = _
    rw [hneg]
    change Set.range minusLabels = _
    simp only [minusLabels, Matrix.range_cons, Matrix.range_empty, Set.union_empty]

set_option maxHeartbeats 2000000 in
theorem a_nonzero : a ≠ 0 := by
  -- Step 4 checks the t-coordinate, which is 1 because t and u differ.
  have hut : u ≠ t := by decide
  have hat : coeff a t = 1 := by
    rw [a_eq, coeff_sub, basis_coeff, basis_coeff, if_pos rfl, if_neg hut, sub_zero]
  intro ha
  have hz : coeff (0 : A) t = 0 := (coefficient t).map_zero
  rw [ha, hz] at hat
  exact zero_ne_one hat

set_option maxHeartbeats 2000000 in
theorem a_fixed : star a = a := by
  have hit : t⁻¹ = t := by decide
  have hiu : u⁻¹ = u := by decide
  simp only [a_eq, map_sub, star_basis, hit, hiu]

set_option maxHeartbeats 2000000 in
theorem products :
    (basis t * basis h⁻¹) * basis h = basis t ∧
    basis h * (basis t * basis h⁻¹) = basis u := by
  -- Step 5 relabels the two endpoints of the transposition by the cycle.
  have h0 : h 0 = 1 := by decide
  have h1 : h 1 = 2 := by decide
  have conjugates : h * t = u * h := by
    change h * Equiv.swap 0 1 = Equiv.swap 1 2 * h
    rw [Equiv.mul_swap_eq_swap_mul, h0, h1]
  constructor
  · rw [basis_mul, basis_mul, mul_assoc, inv_mul_cancel, mul_one]
  · rw [basis_mul, basis_mul, ← mul_assoc, conjugates, mul_assoc, mul_inv_cancel, mul_one]

end
end S3AlgebraBasis

set_option maxHeartbeats 2000000 in
theorem AllAlgebraAndBasisHypotheses : (
let G := Equiv.Perm (Fin 3)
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
) :=
(by
  -- Proposition 3.1, steps 1–5. The support packages the installed ring
  -- laws, trace duality and symmetry, coefficientwise linear inversion, and
  -- the explicitly inverted eigenspace coordinates. The finite transposition
  -- and cycle checks reduce in the kernel.
  -- Samchuck-Schnarch, arXiv:2403.09103v2, Definition 4.3 (p. 20) and
  -- Conjecture 4.4 (p. 21) allow an undotted bubble labeled by a. Here a is
  -- verified to be a nonzero positive eigenlabel and a commutator; the
  -- manuscript's internal cyclicity makes its admissible bubble zero.
  intro G A data t u v h basis a trace star grading x y
  have hxy : x * y = basis t := S3AlgebraBasis.products.1
  have hyx : y * x = basis u := S3AlgebraBasis.products.2
  refine ⟨S3AlgebraBasis.permitted, S3AlgebraBasis.eigenbases,
    S3AlgebraBasis.a_nonzero, S3AlgebraBasis.a_fixed, hxy, hyx, ?_⟩
  rw [hxy, hyx]
  exact data.2.2.1.2)
