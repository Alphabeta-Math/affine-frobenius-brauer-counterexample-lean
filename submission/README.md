# LeftToSolve preparation

[Draft PR #179695](https://github.com/lefttosolve2/open-math-agents/pull/179695) was submitted on 2 December 2026. It contains exactly the full-scope statement and the combined disproof candidate. Native Steps 2–4 are complete for all 15 endpoints; the standalone build and fresh axiom audit passed. The combined Lean 4.33 disproof remains unverified, as disclosed in the PR.

The checker/ package pins the current LeftToSolve Lean4.33.1 and Mathlib0df444a360eaa60ab8c11dca51a86af692955474 environment, separately from the native4.36 workspace. The submitted combined proof is [Final.closed.canonical.draft.lean](checker/final-bridge/Final.closed.canonical.draft.lean); its local source receipt records the pending kernel check. The official formal-conjectures pin checked on2December2026 is9097e2f90e66d2f6244209cb1c07f7120d17ec53.

The source conjecture has not been registered in Lean on LeftToSolve. A faithful original statement and its negation proof, using only allowed imports, must pass the site's current validation and independent statement review. The reference client currently permits same-batch statement and dependent proof. A public repository or local proof alone does not confer site acceptance or research credit.

Read-only policy/source audit: ../docs/research/independent-scope-audit.md. The primary project goal remains the full original conjecture; no scalar-shadow or conditional replacement is authorized.

The [full-scope statement prototype](checker/prototype/full-scope/statements/arxiv-2403.09103.lean) replaces the historical restricted candidate. It compiled strictly on the checker toolchain and passed a [fresh source review](../docs/research/submission-statement-full-scope-independent-review.md). Its separate support-definition axiom audit and the [real official statement check](../evidence/official-checker/statement-receipt.json) passed. The closed disproof and human translation review remain pending. [Detailed evidence](../docs/research/submission-statement-full-scope-evidence.json) distinguishes these checks; the old candidate and receipts remain unchanged as history.
