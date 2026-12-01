import MackeyDiagrams.DotLabels
import MackeyDiagrams.AlgebraDot
import Proofs.CupCapDotSlides
import S3Eigenspaces
import PresentedCore
import Prerequisite
import Mathlib.Data.Multiset.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.GroupTheory.Index
#check MonoidAlgebra.coeff_mul_apply_left
#check MonoidAlgebra.coeff_mul_apply_right
#check MonoidAlgebra.coeff_mul_single_apply
#check MonoidAlgebra.coeff_single_mul_apply
#check MonoidAlgebra.coeff_mapDomainRingEquiv
#check MonoidAlgebra.mapDomainRingEquiv_single
#check MonoidAlgebra.basis_apply
#check Module.Finite.of_basis
#check Module.finrank_eq_card_basis
#check Module.Basis.ext
#check Module.Basis.coord_apply
#check Module.Basis.ofEquivFun
#check Module.Basis.coe_ofEquivFun
#check DirectSum.isInternal_submodule_iff_isCompl
#check DirectSum.IsInternal.submodule_iSup_eq_top
#check SetLike.GradedMonoid
#check LinearMap.BilinForm.toDual_def
#check Module.End.mem_eigenspace_iff
#check Submodule.span_le
#check Submodule.liftQ_mkQ
#check Submodule.mkQ_surjective
#check LinearIndepOn.ne_zero
#check Multiset.toList_singleton
#check Finsupp.domLCongr_single
#check Finsupp.mapDomain_comp
#check Finsupp.mapDomain_equiv_apply
#check Finsupp.lhom_ext'
#check Subgroup.finiteIndex_of_finite
#check MackeyDiagrams.Dot.ext
#check MackeyDiagrams.DotLabel.upDrawing_basis
#check MackeyDiagrams.AlgebraUpDot.eval_apply
#check BrauerPrototype.cup_slide_of_cap_slide
#print axioms BrauerPrototype.cup_slide_of_cap_slide
#print axioms CategoryTheory.RawMonoidal.cup_slide
#print axioms InversionEigenspaceDescription_checked
#print axioms AffineFrobeniusBrauerPresentation
#print axioms CupCapDotSlides
