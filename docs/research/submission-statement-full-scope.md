# Full-scope checker statement update

This new draft supersedes the earlier band-restricted prototype for proof integration. The earlier source, compiled artifact, receipt and hash-bound reviews remain unchanged as historical evidence; they are not reused as acceptance of this corrected scope. No statement or proof has been submitted to LeftToSolve.

New candidate: `submission/checker/prototype/full-scope/statements/arxiv-2403.09103.lean`. The new guarded generator and accepted-endpoint snapshot are in that same `full-scope/` subtree. It reads the accepted native D type with SHA-256 `0d987a8a9a2456397bdc1e3a44b5d846e8f29a60060054fe2b48b4f94490c71a`, not a pending worker draft. No native reviewer output, worker file, proof or state was changed or used as proof evidence.

## Corrected input and placement scope

The source comparator is original arXiv:2403.09103v2, normal Brauer diagrams and the fixed representative set on pp. 19–20, followed by Definition 4.3 and its placement rules on pp. 20–21. The new code mechanically copies the following accepted interface:

- `Representative` is a connected `NormalWord` for the matching. Its type contains **no** `InBand` requirement and no normalization assumption.
- `Cut` separately records any split of that particular word and its connected intermediate wires.
- `Fits` requires a legal bubble height only when the raw bubble chain is nonempty.
- `InBand` is the accepted pairwise cup/cap condition: each cup-cap pair straddles the row in either vertical order. It does not prescribe caps first. If one kind of critical point is absent, the pairwise condition is vacuous.
- `withoutBubbles` constructs a legal empty-chain decoration for every representative and every endpoint marking, using its final cut. No bubble band is required for these diagrams.
- Nonempty chains range over the actual cuts satisfying `Fits`; no alternative representative word is silently substituted to create a cut.

Thus the disjoint cup-before-cap `(2,2)` representative is an admissible input and always has its empty-chain members. A reverse-order legal cut is not excluded merely because its cup occurs first. The old all-matching cap-before-cup construction is neither assumed nor reconstructed in this prototype.

Endpoint positions, full homogeneous eigenspace bases, affine dot counts/order, the fixed source-permitted `Multiset.toList` convention with multiplicities, and the actual unspecialized quotient operations are copied unchanged from the accepted definition. Normalizing a bubble **list order** is distinct from normalizing its underlying Brauer word: only the former is performed, as expressly allowed by Definition 4.3 p.20.

## Positive universal target and exact D connection

`Conjecture44.{u,v,w,x}` retains every permitted field, algebra, Frobenius pairing, even trace, grading, linear involution and compatibility condition; both full homogeneous eigenbases; all boundaries; and **all supplied complete normal representative families**. It is the original positive basis assertion, not a zero-member or trace statement. The registered `main` remains explicitly `Conjecture44.{0,0,0,0}` under the existing universe-scope adjudication. Its one required placeholder is isolated statement-registration syntax and cannot supply proof credit.

The generator copies the accepted D type's complete local construction through `evaluate`, retains its existing `∀ givenRepresentative` binder once, and replaces only the final renderer/range certificate package by the basis assertion for

    Set.range (evaluate givenRepresentative).

This is the actual source-quotient image set. The accepted native D value returns the same given family, renderer and range, with explicit same-family equality, membership at every valid cut, and unconditional empty-chain membership. Those existing fields give the same-set connection by set extensionality; the definition value also computes the range directly. No global existence, representation faithfulness, cyclicity or desired failure is assumed. The actual `(1,1)` family must still be constructed by the eventual concrete disproof.

The Frobenius-data and full source-presentation definitions are reused exactly as accepted, apart from namespace qualification and explicit universe binders. Their actual quotient and proof terms are present in this Mathlib-only file. It imports no native 4.36 artifact or untrusted proof library.

## New verification and remaining limits

The saved official static linter passed anew against the new file and the isolated already-listed-id fixture. Strict elaboration completed with exit code 0 in `compile-attempt-7`, using only the checker package's Lean 4.33.1/Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` cache, `-j1`, `autoImplicit=false` and `relaxedAutoImplicit=false`, the native shared compiler flock and the 6 GiB project slice. Earlier nonblocking attempts yielded to native work before starting Lean. The separate recursive definition audit uses the exact new artifact and the same resource controls; its actual status/exit is recorded in the receipt. No old receipt is rewritten or treated as verification of this file.

The candidate source SHA-256 is `6309d09d9a9a5debb143dd95c951a7d1e5540c388df820ede897a87211fdf74e`. The new 4.33 compiled artifact SHA-256 is `9893e434c685aa23e32533ec9f3f7d077fc8ce0222b491d2ff9fdab28a99a8c4`. Full results and source/cache/artifact bindings are in `submission-statement-full-scope-evidence.json`. Candidate elaboration proves only that the complete definitions and positive conjecture type are well formed. The registration `main` is deliberately unproved; its additional placeholder axiom is never proof evidence.

The separate import audit subsequently completed with exit code 0. All six support definitions use only `propext`, `Classical.choice`, and `Quot.sound`; the question's `main` alone has its required placeholder. Attempts 1–2 remain preserved, and the successful blocking shared-lock call is attempt 3. Root also ran the actual upstream checker with the real catalogue at `b19f4939a2a43b75b6d14d27b0a2d2d1706ed818`; it accepted statement elaboration and explicitly requires human translation review. Hash-bound evidence is in `evidence/official-checker/statement-receipt.json`. This is not a closed-disproof check or site acceptance.

Fresh source-first independent comparison at this exact source hash is recorded separately in `submission-statement-full-scope-independent-review.md` and `.json`; the supervisor reported no concrete source repair. This authoring note does not grant its own independent-review or native acceptance. Human/official statement review remains required. The exact concrete native disproof must be completed, ported from source to the checker version, and connected to the same supplied-family range before any proof submission. The real official statement check is now separately recorded; human statement review and the closed-disproof check remain outstanding. No source-scope claim rests on the superseded band-restricted prototype's prior review.
