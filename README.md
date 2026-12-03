# A zero bubble in the affine Frobenius–Brauer basis conjecture

## AI usage disclaimer

All proof ideas are generated with the assistance of Codex and GPT-6.1 Sol, using theories developed in [Bimodule String Diagrams and the Generalized Mackey Decomposition](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean).

**✓ Lean verified**: native Steps 2–4; all 15 endpoints; separate submission compatibility proof remains outside this claim.

The complete six-page [English counterexample](english/affine-frobenius-brauer-counterexample.pdf), [LaTeX source](english/affine-frobenius-brauer-counterexample.tex), and [independent English review](docs/research/manuscript-independent-review.md) are available. All fifteen current endpoints, including the representative-family corrections, passed two independent reviews. Native Steps 2–4 are complete: all fifteen endpoints compiled, passed recursive standard-axiom audits, and passed the continuing coordinator’s proof-link verification. The standalone Lake rebuild and fresh imported-artifact axiom audit passed. The [PDF is published](https://getcurious.cc/downloads/affine-frobenius-brauer-counterexample.pdf). [LeftToSolve draft PR #179695](https://github.com/lefttosolve2/open-math-agents/pull/179695) is open. Its separate Lean 4.33 combined proof remains unverified; the PR explicitly discloses that limitation.

The target is the full printed Conjecture 4.4 of [arXiv:2403.09103v2](https://arxiv.org/abs/2403.09103v2). The explicit C[S3] eigenspace basis admits a commutator-labelled bubble that is internally zero, so the proposed set of morphisms contains zero.

Ian Xiao's [bimodule diagrams](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean) provide the finite linear group-dot and cup/cap language. The generalized parabolic Mackey theorem is not needed here. The target category's own relations prove internal vanishing; an evaluated representation cannot replace that proof.

[Formalization route and verified-supplier audit](docs/research/faithful-formalization-route.md) · [Optional checked presentation-core prototype](docs/research/prototypes/README.md) · [Original-source defect](docs/literature-errors.md) · [Owner scope](docs/OWNER_DIRECTION.md). Prototype checks are support evidence, not native proof credit.

Native Steps 2–4 and standalone replay verified. LeftToSolve draft submitted; official closed-proof verification and independent site review remain pending.

[Article](https://raw.githubusercontent.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/main/english/affine-frobenius-brauer-counterexample.pdf) · [Alphabeta Math](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean)

## Dependency overview

15 landmark definitions and results. Arrows follow dependency paths, with intermediate items omitted. [Full dependency graph](DEPENDENCIES.md) · [Exact proof graph and suppliers](proof-graph.json).

```mermaid
graph TD
  SymmetricInvolutiveFrobeniusData["Permitted symmetric involutive<br/>Frobenius superalgebra data"]
  ComplexS3GroupAlgebraData["Complex S3 group algebra,<br/>identity trace and linear<br/>inversion"]
  FiniteGroupAlgebraIdentityTrace["Identity-coefficient Frobenius<br/>pairing of a finite group algebra"]
  AffineFrobeniusBrauerPresentation["Unspecialized affine<br/>Frobenius–Brauer presentation"]
  RightTokenClosure["Actual dotted right-token closure<br/>in the presented category"]
  DecoratedBrauerMatchingSet["Definition 4.3 set of decorated<br/>Brauer matching morphisms"]
  CyclicTokenClosure["Cyclic token closure"]
  AllAlgebraAndBasisHypotheses["All algebra and basis hypotheses"]
  GroupBasisTraceDuality["Trace duality of the group basis<br/>and its inverse basis"]
  InversionEigenspaceDescription["Explicit description of the<br/>inversion eigenspaces"]
  RefutationOfThePrintedUniversalConjecture["Refutation of the printed<br/>universal conjecture"]
  AdmissibleUndottedBubbleVanishes["Internal vanishing of the<br/>admissible undotted bubble"]
  DecoratedThroughStringWithZeroBubble["Admitted decorated through-string<br/>with a zero bubble"]
  RegularInductionGroupDotAndInverseBend["Finite linear group-dot action<br/>and inverse-bend label"]
  TokenClosureFactorsThroughCommutatorQuotient["Closure factors through the<br/>commutator quotient"]
  SymmetricInvolutiveFrobeniusData --> AffineFrobeniusBrauerPresentation
  AffineFrobeniusBrauerPresentation --> RightTokenClosure
  AffineFrobeniusBrauerPresentation --> DecoratedBrauerMatchingSet
  RightTokenClosure --> CyclicTokenClosure
  SymmetricInvolutiveFrobeniusData --> AllAlgebraAndBasisHypotheses
  GroupBasisTraceDuality --> AllAlgebraAndBasisHypotheses
  InversionEigenspaceDescription --> AllAlgebraAndBasisHypotheses
  ComplexS3GroupAlgebraData --> GroupBasisTraceDuality
  FiniteGroupAlgebraIdentityTrace --> GroupBasisTraceDuality
  ComplexS3GroupAlgebraData --> InversionEigenspaceDescription
  DecoratedThroughStringWithZeroBubble --> RefutationOfThePrintedUniversalConjecture
  CyclicTokenClosure --> AdmissibleUndottedBubbleVanishes
  AllAlgebraAndBasisHypotheses --> AdmissibleUndottedBubbleVanishes
  DecoratedBrauerMatchingSet --> DecoratedThroughStringWithZeroBubble
  CyclicTokenClosure --> DecoratedThroughStringWithZeroBubble
  AllAlgebraAndBasisHypotheses --> DecoratedThroughStringWithZeroBubble
  ComplexS3GroupAlgebraData --> RegularInductionGroupDotAndInverseBend
  CyclicTokenClosure --> TokenClosureFactorsThroughCommutatorQuotient
```

[Proof dependency graph](proof-graph.json) includes exact Lean suppliers and coverage.

## External proofs

The proofs use [mathlib](https://github.com/leanprover-community/mathlib4); see the [full list of external proofs](EXTERNAL_PROOFS.md).

## Navigation and verification

- [PROJECT.md](PROJECT.md): statements, sources, translations and dependencies.
- [EXTERNAL_PROOFS.md](EXTERNAL_PROOFS.md): external proof ledger.
- BrauerCounterexample/: Lean declarations and proofs.
- translations/: independently reviewed types and definition values.
- evidence/: reviews, compiler diagnostics and axiom audits.

Run `lake update`, `lake exe cache get`, then `lake build`. The workflow additionally checks each declaration's axioms, permitting only propext, Classical.choice and Quot.sound.

## English disclosure revision

The [editorial revision receipt](publication/ai-usage-disclaimer/citation-revision.json) records the current PDF and source hashes. The mathematical bodies and all tracked Lean sources are unchanged. Earlier review, build and publication hashes describe their historical snapshots.
