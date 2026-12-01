import BrauerCounterexample.ComplexS3GroupAlgebraData
import MackeyDiagrams.DotLabels
import MackeyDiagrams.AlgebraDot
import Proofs.CupCapDotSlides

set_option maxHeartbeats 2000000

private abbrev G := Equiv.Perm (Fin 3)
private abbrev H : Subgroup G := ⊥
private abbrev K : Subgroup G := ⊤

private abbrev inclusion (h : H) : (1 : G) * (h : G) * (1 : G)⁻¹ ∈ K :=
  Subgroup.mem_top _

private abbrev strand : MackeyDiagrams.ConjEmbedding H K :=
  MackeyDiagrams.ConjEmbedding.ofConjugator (1 : G) inclusion

-- This audit specializes all four owner companion equations to the
-- regular strand. Its fourth equation uses finite index on both sides.
-- The theorem under review asserts the inverse-label equation.
#check fun (label : MackeyDiagrams.DotLabel Complex strand strand) =>
  let slides := CupCapDotSlides H K 1 1 inclusion inclusion label
  let index : Subgroup.FiniteIndex strand.toHom.range := Subgroup.finiteIndex_of_finite
  And.intro slides.1 (And.intro slides.2.1
    (And.intro slides.2.2.1 (slides.2.2.2 index index)))

#print axioms MackeyDiagrams.DotLabel.eval_upDrawing
#print axioms MackeyDiagrams.Diagram.eval_linearUpDot_apply
#print axioms MackeyDiagrams.freeLift_single
#print axioms MackeyDiagrams.AlgebraUpDot.eval_apply
#print axioms MackeyDiagrams.AlgebraUpDot.eval_ofGroupDot
#print axioms MackeyDiagrams.Dot.inverse
#print axioms CupCapDotSlides
