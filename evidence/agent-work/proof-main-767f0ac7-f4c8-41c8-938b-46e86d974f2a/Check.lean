import MackeyDiagrams.DotLabels
import MackeyDiagrams.AlgebraDot
import Proofs.CupCapDotSlides
import BrauerCounterexample.ComplexS3GroupAlgebraData

set_option maxHeartbeats 2000000

theorem RegularInductionGroupDotAndInverseBend : (
let G := Equiv.Perm (Fin 3)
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
) :=
(by
  classical
  intro G A a star H K strand reindex
  -- Manuscript §5, first calculation. With a trivial source, the
  -- intertwining equation reduces to multiplication by 1 on both sides.
  let e : K ≃* G := Subgroup.topEquiv
  let index : MackeyDiagrams.Dot strand strand ≃ G :=
    { toFun := fun d => e d.element
      invFun := fun g =>
        { element := e.symm g
          intertwines := by
            intro h
            have hh : h = 1 := Subtype.ext (Subgroup.mem_bot.mp h.property)
            simp [hh] }
      left_inv := fun d => MackeyDiagrams.Dot.ext (e.symm_apply_apply d.element)
      right_inv := e.apply_symm_apply }
  have hindex (d : MackeyDiagrams.Dot strand strand) : index d = e d.element := rfl
  refine ⟨index, ?_⟩
  intro coords label drawing action
  refine ⟨hindex, ?_, ?_⟩
  · -- Write the manuscript's two terms in the owner's eligible-dot basis.
    let t : G := ComplexS3GroupAlgebraData.1.1
    let u : G := ComplexS3GroupAlgebraData.1.2.1
    have ha : a = MonoidAlgebra.single t 1 - MonoidAlgebra.single u 1 :=
      ComplexS3GroupAlgebraData.2.2.1.property
    have hlabel :
        label = Finsupp.single (index.symm t) 1 - Finsupp.single (index.symm u) 1 := by
      apply coords.injective
      have hcoords : coords label = MonoidAlgebra.coeff a :=
        coords.apply_symm_apply _
      rw [hcoords, ha, MonoidAlgebra.coeff_sub, map_sub]
      change Finsupp.single t 1 - Finsupp.single u 1 =
        Finsupp.domLCongr (R := Complex) index (Finsupp.single (index.symm t) 1) -
          Finsupp.domLCongr (R := Complex) index (Finsupp.single (index.symm u) 1)
      simp only [Finsupp.domLCongr_single, Equiv.apply_symm_apply]
    -- The evaluated finite drawing is linear in its label. The verified
    -- owner group-dot bridge computes each singleton via right multiplication.
    intro z
    let w : MonoidAlgebra Complex K := reindex.symm z
    let onDot (d : MackeyDiagrams.Dot strand strand) : K →₀ Complex :=
      (MackeyDiagrams.Diagram.upDot (R := Complex) d).eval.toLinearMap w.coeff
    have hdot (d : MackeyDiagrams.Dot strand strand) :
        onDot d = (w * MonoidAlgebra.single d.element 1).coeff := by
      dsimp only [onDot]
      rw [← MackeyDiagrams.AlgebraUpDot.eval_ofGroupDot,
        MackeyDiagrams.AlgebraUpDot.eval_apply, MonoidAlgebra.ofCoeff_coeff]
      rfl
    have haction :
        action w.coeff =
          (w * MonoidAlgebra.single (index.symm t).element 1).coeff -
            (w * MonoidAlgebra.single (index.symm u).element 1).coeff := by
      change (MackeyDiagrams.DotLabel.upDrawing label).interpret.eval.toLinearMap w.coeff = _
      rw [MackeyDiagrams.DotLabel.eval_upDrawing,
        MackeyDiagrams.Diagram.eval_linearUpDot_apply]
      change MackeyDiagrams.freeLift Complex onDot label = _
      rw [hlabel, map_sub]
      simp only [MackeyDiagrams.freeLift_single, one_smul, hdot]
    -- Transport the product from the top subgroup to the ambient group
    -- algebra, which is the coordinate convention of §3 and §5.
    have hsingle (g : G) :
        reindex (MonoidAlgebra.single (index.symm g).element 1) =
          MonoidAlgebra.single g 1 := by
      change MonoidAlgebra.mapDomainRingEquiv Complex e
        (MonoidAlgebra.single (index.symm g).element 1) = _
      rw [MonoidAlgebra.mapDomainRingEquiv_single, ← hindex, Equiv.apply_symm_apply]
    change reindex (MonoidAlgebra.ofCoeff (action w.coeff)) = z * a
    rw [haction, MonoidAlgebra.ofCoeff_sub, MonoidAlgebra.ofCoeff_coeff,
      MonoidAlgebra.ofCoeff_coeff, map_sub, map_mul, map_mul,
      hsingle, hsingle, ha, mul_sub,
      show reindex w = z from reindex.apply_symm_apply z]
  · -- The owner bend uses the pushforward along Dot.inverse. Reindexing
    -- this pushforward commutes with inversion, so equation (5) applies.
    -- The evaluated owner cup/cap slides are companion equalities in
    -- the induction bimodule (see the specialized audit in OwnerConnection.lean).
    -- The target category uses its own relations.
    intro c
    have hinverse : (index : MackeyDiagrams.Dot strand strand → G) ∘
        MackeyDiagrams.Dot.inverse = (Equiv.inv G : G → G) ∘ index := by
      funext d
      change e d.element⁻¹ = (e d.element)⁻¹
      exact map_inv e d.element
    have hcoords (b : MackeyDiagrams.DotLabel Complex strand strand) :
        coords b = Finsupp.mapDomain index b :=
      Finsupp.equivMapDomain_eq_mapDomain index b
    have hstar (z : A) (g : G) : MonoidAlgebra.coeff (star z) g = z.coeff g⁻¹ :=
      ComplexS3GroupAlgebraData.2.2.2.2.1.property z g
    ext g
    rw [hstar, MonoidAlgebra.coeff_ofCoeff, hcoords, ← Finsupp.mapDomain_comp, hinverse,
      Finsupp.mapDomain_comp, Finsupp.mapDomain_equiv_apply, ← hcoords]
    rfl)

#print axioms RegularInductionGroupDotAndInverseBend
