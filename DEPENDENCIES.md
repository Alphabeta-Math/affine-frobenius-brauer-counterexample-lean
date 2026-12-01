# Full dependency graph

Every active planned endpoint and its immediate dependencies. [Exact proof suppliers and verification](proof-graph.json).

```mermaid
graph TD
  SymmetricInvolutiveFrobeniusData["SymmetricInvolutiveFrobeniusData"]
  ComplexS3GroupAlgebraData["ComplexS3GroupAlgebraData"]
  FiniteGroupAlgebraIdentityTrace["FiniteGroupAlgebraIdentityTrace"]
  AffineFrobeniusBrauerPresentation["AffineFrobeniusBrauerPresentation"]
  SymmetricInvolutiveFrobeniusData --> AffineFrobeniusBrauerPresentation
  RightTokenClosure["RightTokenClosure"]
  AffineFrobeniusBrauerPresentation --> RightTokenClosure
  DecoratedBrauerMatchingSet["DecoratedBrauerMatchingSet"]
  AffineFrobeniusBrauerPresentation --> DecoratedBrauerMatchingSet
  CyclicTokenClosure["CyclicTokenClosure"]
  RightTokenClosure --> CyclicTokenClosure
  AffineFrobeniusBrauerPresentation --> CyclicTokenClosure
  AllAlgebraAndBasisHypotheses["AllAlgebraAndBasisHypotheses"]
  SymmetricInvolutiveFrobeniusData --> AllAlgebraAndBasisHypotheses
  ComplexS3GroupAlgebraData --> AllAlgebraAndBasisHypotheses
  GroupBasisTraceDuality --> AllAlgebraAndBasisHypotheses
  InversionEigenspaceDescription --> AllAlgebraAndBasisHypotheses
  FiniteGroupAlgebraIdentityTrace --> AllAlgebraAndBasisHypotheses
  GroupBasisTraceDuality["GroupBasisTraceDuality"]
  ComplexS3GroupAlgebraData --> GroupBasisTraceDuality
  FiniteGroupAlgebraIdentityTrace --> GroupBasisTraceDuality
  InversionEigenspaceDescription["InversionEigenspaceDescription"]
  ComplexS3GroupAlgebraData --> InversionEigenspaceDescription
  RefutationOfThePrintedUniversalConjecture["RefutationOfThePrintedUniversalConjecture"]
  AllAlgebraAndBasisHypotheses --> RefutationOfThePrintedUniversalConjecture
  DecoratedThroughStringWithZeroBubble --> RefutationOfThePrintedUniversalConjecture
  DecoratedBrauerMatchingSet --> RefutationOfThePrintedUniversalConjecture
  ComplexS3GroupAlgebraData --> RefutationOfThePrintedUniversalConjecture
  AffineFrobeniusBrauerPresentation --> RefutationOfThePrintedUniversalConjecture
  AdmissibleUndottedBubbleVanishes["AdmissibleUndottedBubbleVanishes"]
  AllAlgebraAndBasisHypotheses --> AdmissibleUndottedBubbleVanishes
  CyclicTokenClosure --> AdmissibleUndottedBubbleVanishes
  RightTokenClosure --> AdmissibleUndottedBubbleVanishes
  ComplexS3GroupAlgebraData --> AdmissibleUndottedBubbleVanishes
  DecoratedThroughStringWithZeroBubble["DecoratedThroughStringWithZeroBubble"]
  AllAlgebraAndBasisHypotheses --> DecoratedThroughStringWithZeroBubble
  AdmissibleUndottedBubbleVanishes --> DecoratedThroughStringWithZeroBubble
  DecoratedBrauerMatchingSet --> DecoratedThroughStringWithZeroBubble
  RightTokenClosure --> DecoratedThroughStringWithZeroBubble
  ComplexS3GroupAlgebraData --> DecoratedThroughStringWithZeroBubble
  AffineFrobeniusBrauerPresentation --> DecoratedThroughStringWithZeroBubble
  RegularInductionGroupDotAndInverseBend["RegularInductionGroupDotAndInverseBend"]
  ComplexS3GroupAlgebraData --> RegularInductionGroupDotAndInverseBend
  TokenClosureFactorsThroughCommutatorQuotient["TokenClosureFactorsThroughCommutatorQuotient"]
  CyclicTokenClosure --> TokenClosureFactorsThroughCommutatorQuotient
  RightTokenClosure --> TokenClosureFactorsThroughCommutatorQuotient
  AffineFrobeniusBrauerPresentation --> TokenClosureFactorsThroughCommutatorQuotient
```
