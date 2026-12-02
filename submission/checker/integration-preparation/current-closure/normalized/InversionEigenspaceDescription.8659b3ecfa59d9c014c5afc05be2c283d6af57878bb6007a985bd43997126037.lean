import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import BrauerCounterexample.ComplexS3GroupAlgebraData



-- Ian Xiao, Proposition 3.1, step 3, through the two span equalities.
-- The finite bijection checks the six named permutations by kernel reduction.
-- Basis.sum_repr and Fintype.sum_equiv express the coefficient expansion.
-- The reverse inclusions check the generators directly. The negative
-- coefficient equation is solved by dividing by 2 over Complex.
--
-- Reuse S3Eigenspaces.inversion_eigenspaces from the checked prototype at
-- b79466287cd5dae6cd03293ff11aa8d2b8848d19. Its checked wrapper binds the
-- reviewed endpoint to the accepted data value. Here the support refers to
-- the imported project definition of ComplexS3GroupAlgebraData.
--
-- Samchuck-Schnarch, arXiv:2403.09103v2, Definition 4.3 (p. 20) and
-- Conjecture 4.4 (p. 21): the chosen positive eigenlabel (12) - (23) is a
-- commutator. The manuscript's token-slide identity makes its admissible
-- undotted bubble zero, yielding a zero member of the proposed D(1,1)
-- basis. That refutation belongs to the later diagrammatic endpoints.

/- Support snippet for the native endpoint author. Requires the exact accepted
ComplexS3GroupAlgebraData declaration and the imports listed in S3Eigenspaces.lean.
This is external support only; adoption/review/proof credit belongs to the native
workflow. The source below is extracted verbatim from the compiled helper.
-/
namespace S3Eigenspaces

open scoped BigOperators

noncomputable section

set_option maxHeartbeats 2000000 in
abbrev G := Equiv.Perm (Fin 3)
set_option maxHeartbeats 2000000 in
abbrev A := MonoidAlgebra Complex G
set_option maxHeartbeats 2000000 in
abbrev data := _root_.ComplexS3GroupAlgebraData
set_option maxHeartbeats 2000000 in
abbrev t : G := data.1.1
set_option maxHeartbeats 2000000 in
abbrev u : G := data.1.2.1
set_option maxHeartbeats 2000000 in
abbrev v : G := data.1.2.2.1
set_option maxHeartbeats 2000000 in
abbrev h : G := data.1.2.2.2
set_option maxHeartbeats 2000000 in
abbrev basis : Module.Basis G Complex A := data.2.1
set_option maxHeartbeats 2000000 in
abbrev star : A →ₗ[Complex] A := data.2.2.2.2.1.1.toLinearMap
set_option maxHeartbeats 2000000 in
abbrev coeff (z : A) (g : G) : Complex := MonoidAlgebra.coeff z g

set_option maxHeartbeats 2000000 in
theorem star_coeff (z : A) (g : G) : coeff (star z) g = coeff z g⁻¹ :=
  data.2.2.2.2.1.2 z g

set_option maxHeartbeats 2000000 in
theorem basis_coeff (g k : G) : coeff (basis g) k = if g = k then 1 else 0 := by
  change (Finsupp.single g (1 : Complex)) k = _
  exact Finsupp.single_apply

set_option maxHeartbeats 2000000 in
theorem coefficient_neg (z : A) (g : G) : coeff (-z) g = -coeff z g := rfl

set_option maxHeartbeats 2000000 in
private theorem inv_t : t⁻¹ = t := by decide
set_option maxHeartbeats 2000000 in
private theorem inv_u : u⁻¹ = u := by decide
set_option maxHeartbeats 2000000 in
private theorem inv_v : v⁻¹ = v := by decide

-- English Proposition 3.1 step 3: the only inversion orbit of size two
-- is {h,h^-1}. This finite check is kernel reduction, not native_decide.
set_option maxHeartbeats 2000000 in
def enumerate : Fin 6 → G := ![1, t, u, v, h, h⁻¹]
set_option maxHeartbeats 2000000 in
private theorem enumerate_bijective : Function.Bijective enumerate := by decide
set_option maxHeartbeats 2000000 in
noncomputable def enumerateEquiv : Fin 6 ≃ G := Equiv.ofBijective enumerate enumerate_bijective

-- Compare actual group-algebra coefficients, retaining complex-linearity.
set_option maxHeartbeats 2000000 in
theorem star_basis (g : G) : star (basis g) = basis g⁻¹ := by
  ext k
  change coeff (star (basis g)) k = coeff (basis g⁻¹) k
  calc
    coeff (star (basis g)) k = coeff (basis g) k⁻¹ := star_coeff _ _
    _ = (if g = k⁻¹ then 1 else 0) := basis_coeff _ _
    _ = (if g⁻¹ = k then 1 else 0) := by simp only [inv_eq_iff_eq_inv]
    _ = coeff (basis g⁻¹) k := (basis_coeff _ _).symm

set_option maxHeartbeats 2000000 in
theorem coefficient_expansion (z : A) :
    z = coeff z 1 • basis 1 + coeff z t • basis t + coeff z u • basis u +
      coeff z v • basis v + coeff z h • basis h + coeff z h⁻¹ • basis h⁻¹ := by
  have hb : (∑ g : G, coeff z g • basis g) = z := basis.sum_repr z
  have he : (∑ i : Fin 6, coeff z (enumerate i) • basis (enumerate i)) =
      ∑ g : G, coeff z g • basis g :=
    Fintype.sum_equiv enumerateEquiv _ _ (fun _ => rfl)
  calc
    z = ∑ g : G, coeff z g • basis g := hb.symm
    _ = ∑ i : Fin 6, coeff z (enumerate i) • basis (enumerate i) := he.symm
    _ = _ := by simp [Fin.sum_univ_succ, enumerate, add_assoc]

-- A vector fixed by inversion has equal coefficients on the two-cycle.
set_option maxHeartbeats 2000000 in
theorem fixed_pair {z : A} (hz : star z = z) : coeff z h⁻¹ = coeff z h := by
  simpa only [star_coeff] using congrArg (fun b => coeff b h) hz

-- A negative eigenvector has zero coefficient at every fixed permutation.
set_option maxHeartbeats 2000000 in
theorem neg_fixed_zero {z : A} (hz : star z = -z) {g : G} (hg : g⁻¹ = g) :
    coeff z g = 0 := by
  have hc := congrArg (fun b => coeff b g) hz
  simp only [star_coeff, hg, coefficient_neg] at hc
  linear_combination hc / 2

set_option maxHeartbeats 2000000 in
theorem neg_pair {z : A} (hz : star z = -z) : coeff z h⁻¹ = -coeff z h := by
  simpa only [star_coeff, coefficient_neg] using
    congrArg (fun b => coeff b h) hz

-- These identities are the coordinate reconstruction in the English proof.
set_option maxHeartbeats 2000000 in
theorem fixed_expansion {z : A} (hz : star z = z) :
    z = coeff z 1 • basis 1 + coeff z t • basis t + coeff z u • basis u +
      coeff z v • basis v + coeff z h • (basis h + basis h⁻¹) := by
  have he := coefficient_expansion z
  rw [fixed_pair hz] at he
  simpa only [smul_add, add_assoc] using he

set_option maxHeartbeats 2000000 in
theorem neg_expansion {z : A} (hz : star z = -z) :
    z = coeff z h • (basis h - basis h⁻¹) := by
  have he := coefficient_expansion z
  rw [neg_fixed_zero hz (inv_one : (1 : G)⁻¹ = 1), neg_fixed_zero hz inv_t,
    neg_fixed_zero hz inv_u, neg_fixed_zero hz inv_v, neg_pair hz] at he
  simpa only [zero_smul, zero_add, neg_smul, smul_sub, smul_neg, smul_add, sub_eq_add_neg] using he

set_option maxHeartbeats 2000000 in
theorem inversion_eigenspaces :
    Module.End.eigenspace star (1 : Complex) =
      Submodule.span Complex {basis 1, basis t, basis u, basis v, basis h + basis h⁻¹} ∧
    Module.End.eigenspace star (-1 : Complex) =
      Submodule.span Complex {basis h - basis h⁻¹} := by
  classical
  constructor
  · apply le_antisymm
    · intro z hz
      have hfix : star z = z := by
        simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp hz
      rw [fixed_expansion hfix]
      apply add_mem
      · apply add_mem
        · apply add_mem
          · apply add_mem
            · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
            · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
          · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · apply Submodule.span_le.mpr
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      all_goals
        apply Module.End.mem_eigenspace_iff.mpr
        simp only [one_smul, map_add, star_basis, inv_one, inv_t, inv_u, inv_v,
          inv_inv, add_comm]
  · apply le_antisymm
    · intro z hz
      have hneg : star z = -z := by
        simpa only [neg_one_smul] using Module.End.mem_eigenspace_iff.mp hz
      rw [neg_expansion hneg]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · apply Submodule.span_le.mpr
      intro z hz
      simp only [Set.mem_singleton_iff] at hz
      subst z
      apply Module.End.mem_eigenspace_iff.mpr
      simp only [neg_one_smul, map_sub, star_basis, inv_inv]
      abel

end
end S3Eigenspaces

set_option maxHeartbeats 2000000 in
theorem InversionEigenspaceDescription : (
let data := _root_.ComplexS3GroupAlgebraData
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
) :=
(by
  exact S3Eigenspaces.inversion_eigenspaces)
