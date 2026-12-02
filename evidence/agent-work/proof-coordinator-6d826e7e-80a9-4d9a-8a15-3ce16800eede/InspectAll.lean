import BrauerCounterexample.SymmetricInvolutiveFrobeniusData
import BrauerCounterexample.ComplexS3GroupAlgebraData
import BrauerCounterexample.FiniteGroupAlgebraIdentityTrace
import BrauerCounterexample.AffineFrobeniusBrauerPresentation
import BrauerCounterexample.RightTokenClosure
import BrauerCounterexample.DecoratedBrauerMatchingSet
import BrauerCounterexample.CyclicTokenClosure
import BrauerCounterexample.AllAlgebraAndBasisHypotheses
import BrauerCounterexample.GroupBasisTraceDuality
import BrauerCounterexample.InversionEigenspaceDescription
import BrauerCounterexample.RefutationOfThePrintedUniversalConjecture
import BrauerCounterexample.AdmissibleUndottedBubbleVanishes
import BrauerCounterexample.DecoratedThroughStringWithZeroBubble
import BrauerCounterexample.RegularInductionGroupDotAndInverseBend
import BrauerCounterexample.TokenClosureFactorsThroughCommutatorQuotient
import Lean.Elab.Command
open Lean in
run_cmd do
  let env ← getEnv
  for root in [`SymmetricInvolutiveFrobeniusData, `ComplexS3GroupAlgebraData, `FiniteGroupAlgebraIdentityTrace, `AffineFrobeniusBrauerPresentation, `RightTokenClosure, `DecoratedBrauerMatchingSet, `CyclicTokenClosure, `AllAlgebraAndBasisHypotheses, `GroupBasisTraceDuality, `InversionEigenspaceDescription, `RefutationOfThePrintedUniversalConjecture, `AdmissibleUndottedBubbleVanishes, `DecoratedThroughStringWithZeroBubble, `RegularInductionGroupDotAndInverseBend, `TokenClosureFactorsThroughCommutatorQuotient] do
    let some moduleId := env.getModuleIdxFor? root
      | throwError "Missing module for {root}"
    let mut todo := #[root]
    let mut seen : Array Name := #[]
    let mut foreign : Array (String × Name × Name) := #[]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.push n
      let some ci := env.find? n | throwError "Missing declaration {n}"
      let valueConstants := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
      let typeLabel := if n == root then "root-type" else "support-type"
      for (label, refs) in [(typeLabel, ci.type.getUsedConstants), ("value", valueConstants)] do
        for ref in refs do
          if env.getModuleIdxFor? ref == some moduleId then
            todo := todo.push ref
          else if !foreign.any (fun p => p.1 == label && p.2.1 == ref) then
            foreign := foreign.push (label, ref, n)
    IO.println s!"START|{root}|{seen.size}"
    for (kind, ref, originDecl) in foreign do
      let mod := ((env.getModuleIdxFor? ref).bind fun idx => env.allImportedModuleNames[idx.toNat]?).getD .anonymous
      IO.println s!"{kind}|{mod}|{ref}|{originDecl}"
