# Mathlib-only disproof integration route

Preparation only: no compilation, native edits, proof credit, publication or final disproof was performed here. `prepare.py` records source hashes, actual available port artifacts and deterministic dependency order in `manifest.json`. `flatten_verified.py` is a fail-closed support-only draft; it currently emits nothing because the closure is incomplete. It never generates `OMA.disproof` or a placeholder for it.

## Exact closure

The registered final endpoint has thirteen transitive planned suppliers including itself. The deterministic order is in the manifest. Seven required source modules already have verified checker-version ports: Frobenius data, concrete S3 data, finite-group trace, group trace duality, inversion eigenspaces, all algebra/basis hypotheses, and the complete presentation with its generic support.

The remaining six need completed, verified checker closure sources/artifacts: `RightTokenClosure`, `CyclicTokenClosure`, `AdmissibleUndottedBubbleVanishes`, `DecoratedBrauerMatchingSet`, `DecoratedThroughStringWithZeroBubble`, and `RefutationOfThePrintedUniversalConjecture`. Right's native source is now engine-verified; its checker port is being prepared separately. This note does not confer port status on that active work. The exact final native proof is still pending.

`RegularInductionGroupDotAndInverseBend` is not in the dependency closure. Neither is the separate `TokenClosureFactorsThroughCommutatorQuotient` corollary. The existing verified required modules import only Mathlib and other required native modules, and contain no owner/Mackey reference. Future missing sources must pass the same dependency check; actual final compilation without owner modules is the conclusive exclusion check. Xiao's language retains its explanatory role in the manuscript without becoming an unnecessary proof-library dependency.

## Constant connections

The public source is the fresh full-scope statement, SHA-256 `6309d09d9a9a5debb143dd95c951a7d1e5540c388df820ede897a87211fdf74e`. The native accepted final translation is now the migrated given-family version: its positive local `smallUniverseInstance` quantifies all supplied representative families, and its concrete existential requires an actual `(1,1)` family. Its second conjunction projection is therefore the intended negative universal statement. No native final proof is available to take that projection yet.

The preparation script establishes the following **source comparisons**, not a new kernel proof:

1. The native Frobenius-data type/value and public `OMA.S_arxiv_2403_09103.SymmetricInvolutiveFrobeniusData` are identical after namespace qualification, explicit universe naming and whitespace normalization.
2. The same holds for the entire presentation type/value. The checker presentation source is byte-identical to the engine-verified native source. The seven ports use the same pinned Mathlib as the public statement. No native 4.36 artifact may be imported into this integration.
3. The public `Conjecture44` geometry/rendering prefix is exactly the current accepted D prefix, including full normal-word inputs, `Cut`, conditional `Fits`, pairwise either-order/one-kind-vacuous `InBand`, all empty-chain members and fixed multiset ordering. It asserts basis for `Set.range (evaluate givenRepresentative)`.
4. Native D's actual value returns `givenRepresentative`, `render := evaluate givenRepresentative`, and `D := Set.range render`. Therefore its set projection `.2.2.1` reduces to that same range. The local domain extractor in the final endpoint is just its dependent function's first argument type and reduces away.
5. Native final `LinearOperations`, `homOperations`, `hasLinearStructure` and `isBasis` have the public wrappers' same bodies at universe zero. `independent` is used only for the additional concrete conclusion. No indexed-family basis replaces the set basis.

After flattening and checker-version elaboration, delta/zeta reduction of these transparent definitions is expected to identify native `smallUniverseInstance` with public `Conjecture44.{0,0,0,0}`. The identical `Classical.choice` constructions are recomputed from the same 4.33 source/library definitions; proof fields use proof irrelevance. This is not a cross-version artifact comparison. A genuine category-equivalence or faithfulness theorem is unnecessary.

Keep the native definition bodies unchanged initially. If conversion is expensive, transparent aliases of the two native definition names to the already imported public Frobenius/presentation definitions can remove duplicate unfolding, but that is an optional source adaptation requiring its own exact checker replay; it is not pre-verified here.

## Small explicit bridge if reduction needs help

For fixed data/bases/boundary/family `rho`, let `N` be the native D result. The needed bridge is only

    N.2.2.1 = Set.range (evaluate rho).

If the definition is unfolded, this is computational. If keeping it opaque for performance, its existing certificates suffice:

- `N.2.2.2.1`: renderer equals the specified evaluator;
- `N.2.2.2.2.1`: membership is exactly existence of a rendered diagram;
- `N.2.2.2.2.2.2.2`: returned representative family equals the given family.

Use the last equality to identify the dependent diagram domain, then set extensionality and the first two certificates give the range equality. This is a local rewriting bridge, not a new mathematical supplier or assumption. Rewriting it transports the identical basis predicate. Introducing all public universal arguments then produces the native positive proposition, which the verified final endpoint's `.2` will contradict. No all-matching normalization, scalar trace model, new basis theorem, or every-universe `ULift` construction is needed.

No final `exact`/`rfl` bridge was compiled here. The exact converted proposition and the recursive axiom audit must be checked once the actual final proof and all checker ports exist. Do not claim that the native theorem name alone already proves the public declaration.

## Deterministic flattening and policy

1. Freeze the finally accepted translations, native closed graph, engine source hashes and checker port source/artifact/audit receipts. Refresh the manifest; all thirteen entries must be available. The current tool recognizes the existing seven audited ports; extend its receipt inventory only when actual new receipts exist.
2. Concatenate complete verified checker sources in manifest dependency order, retaining generic helpers, private proofs and namespace/section boundaries. Strip only covered native imports and collect Mathlib imports. Start the eventual proof with exactly `import OMAStatements.S_arxiv_2403_09103`; additional imports must be Mathlib-only. Do not import diagnostics, native artifacts or owner libraries.
3. Normalize Right's three local syntactic conveniences by the trusted development-only procedure in `RIGHT_SYNTAX_PLAN.md`, then recompile/audit that normalized module. Do not attempt regex precedence edits or replace the actual law construction by assumed generic laws. Other custom syntax/commands cause the draft flattener to stop.
4. Replace global numeric option commands by permitted numeric `set_option ... in` wrappers on the affected declarations. Keep proof expressions and methods. No global option, `attribute`, audit `#` command, unsupported attribute, custom macro/notation or extra placeholder belongs in the submitted file. The draft flattener does these narrow numeric-option/import transformations and otherwise fails closed; it is not a substitute for the official linter or Lean replay. Private-name/namespace collisions, if any, require transparent renaming and rechecking.
5. Re-elaborate the full flattened support under 4.33, then perform the exact public-target bridge. The eventual terminal declaration must be `theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_09103.main)`. Its body must use definitions and verified proof terms, never the unproved imported `main` theorem itself. No terminal declaration or dummy body is emitted by these preparation tools.
6. Run the real pinned official linter/checker and recursive axiom audit of the actual final disproof. Permit only `propext`, `Classical.choice`, `Quot.sound`; in particular `sorryAx` from the registration placeholder must not enter the proof. Check the 512 KiB file cap on the complete source, and retain all transformed-source and dependency hashes. Official acceptance and independent/human statement review remain separate.

The algebra ports retain the manuscript's trace-duality, coordinate eigenspace/basis and permutation argument. The presentation/closure route retains internal token/cup/cap reasoning. Flattening is packaging plus narrowly recorded syntax compatibility; it must not change those methods or weaken the public target.
