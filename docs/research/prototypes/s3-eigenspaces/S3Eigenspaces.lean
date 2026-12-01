import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Group.End
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 2000000

/- Checked external support only: no native endpoint credit.
The following definition is copied literally from the accepted translation
ComplexS3GroupAlgebraData.json (type and value), not replaced by a hypothetical
record. All coefficients and inversion are complex-linear. English source:
Proposition 3.1 step 3 of english/affine-frobenius-brauer-counterexample.tex.
-/
noncomputable def ComplexS3GroupAlgebraData : (let G := Equiv.Perm (Fin 3)
let A := MonoidAlgebra Complex G
Σ permutations : G × G × G × G,
  Σ basis : Module.Basis G Complex A,
    {a : A // a = basis permutations.1 - basis permutations.2.1} ×
    {τ : A →ₗ[Complex] Complex // ∀ z : A, τ z = MonoidAlgebra.coeff z (1 : G)} ×
    {star : A ≃ₗ[Complex] A // ∀ (z : A) (g : G),
      MonoidAlgebra.coeff (star z) g = MonoidAlgebra.coeff z g⁻¹} ×
    {grading : ZMod 2 → Submodule Complex A // grading 0 = ⊤ ∧ grading 1 = ⊥}) :=
(let G := Equiv.Perm (Fin 3)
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
    · exact ite_eq_right (by decide)⟩⟩)

namespace S3Eigenspaces

open scoped BigOperators

noncomputable section

abbrev G := Equiv.Perm (Fin 3)
abbrev A := MonoidAlgebra Complex G
abbrev data := _root_.ComplexS3GroupAlgebraData
abbrev t : G := data.1.1
abbrev u : G := data.1.2.1
abbrev v : G := data.1.2.2.1
abbrev h : G := data.1.2.2.2
abbrev basis : Module.Basis G Complex A := data.2.1
abbrev star : A →ₗ[Complex] A := data.2.2.2.2.1.1.toLinearMap
abbrev coeff (z : A) (g : G) : Complex := MonoidAlgebra.coeff z g

theorem star_coeff (z : A) (g : G) : coeff (star z) g = coeff z g⁻¹ :=
  data.2.2.2.2.1.2 z g

theorem basis_coeff (g k : G) : coeff (basis g) k = if g = k then 1 else 0 := by
  change (Finsupp.single g (1 : Complex)) k = _
  exact Finsupp.single_apply

theorem coefficient_neg (z : A) (g : G) : coeff (-z) g = -coeff z g := rfl

private theorem inv_t : t⁻¹ = t := by decide
private theorem inv_u : u⁻¹ = u := by decide
private theorem inv_v : v⁻¹ = v := by decide

-- English Proposition 3.1 step 3: the only inversion orbit of size two
-- is {h,h^-1}. This finite check is kernel reduction, not native_decide.
def enumerate : Fin 6 → G := ![1, t, u, v, h, h⁻¹]
private theorem enumerate_bijective : Function.Bijective enumerate := by decide
noncomputable def enumerateEquiv : Fin 6 ≃ G := Equiv.ofBijective enumerate enumerate_bijective

-- Compare actual group-algebra coefficients, retaining complex-linearity.
theorem star_basis (g : G) : star (basis g) = basis g⁻¹ := by
  ext k
  change coeff (star (basis g)) k = coeff (basis g⁻¹) k
  calc
    coeff (star (basis g)) k = coeff (basis g) k⁻¹ := star_coeff _ _
    _ = (if g = k⁻¹ then 1 else 0) := basis_coeff _ _
    _ = (if g⁻¹ = k then 1 else 0) := by simp only [inv_eq_iff_eq_inv]
    _ = coeff (basis g⁻¹) k := (basis_coeff _ _).symm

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
theorem fixed_pair {z : A} (hz : star z = z) : coeff z h⁻¹ = coeff z h := by
  simpa only [star_coeff] using congrArg (fun b => coeff b h) hz

-- A negative eigenvector has zero coefficient at every fixed permutation.
theorem neg_fixed_zero {z : A} (hz : star z = -z) {g : G} (hg : g⁻¹ = g) :
    coeff z g = 0 := by
  have hc := congrArg (fun b => coeff b g) hz
  simp only [star_coeff, hg, coefficient_neg] at hc
  linear_combination hc / 2

theorem neg_pair {z : A} (hz : star z = -z) : coeff z h⁻¹ = -coeff z h := by
  simpa only [star_coeff, coefficient_neg] using
    congrArg (fun b => coeff b h) hz

-- These identities are the coordinate reconstruction in the English proof.
theorem fixed_expansion {z : A} (hz : star z = z) :
    z = coeff z 1 • basis 1 + coeff z t • basis t + coeff z u • basis u +
      coeff z v • basis v + coeff z h • (basis h + basis h⁻¹) := by
  have he := coefficient_expansion z
  rw [fixed_pair hz] at he
  simpa only [smul_add, add_assoc] using he

theorem neg_expansion {z : A} (hz : star z = -z) :
    z = coeff z h • (basis h - basis h⁻¹) := by
  have he := coefficient_expansion z
  rw [neg_fixed_zero hz (inv_one : (1 : G)⁻¹ = 1), neg_fixed_zero hz inv_t,
    neg_fixed_zero hz inv_u, neg_fixed_zero hz inv_v, neg_pair hz] at he
  simpa only [zero_smul, zero_add, neg_smul, smul_sub, smul_neg, smul_add, sub_eq_add_neg] using he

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

-- Exact accepted statement, with its actual accepted data value.
theorem InversionEigenspaceDescription_checked :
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
  Submodule.span Complex {basis h - basis (h⁻¹)} :=
  S3Eigenspaces.inversion_eigenspaces

#print axioms InversionEigenspaceDescription_checked
#print axioms S3Eigenspaces.coefficient_expansion
#print axioms S3Eigenspaces.neg_expansion
