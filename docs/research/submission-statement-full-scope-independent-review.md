# Independent source review of the full-scope checker statement

**Source-fidelity decision: suitable for further integration; no concrete source-level repair identified. Compilation and technical acceptance remain pending.** This is not an official statement acceptance, native reviewer verdict, proof credit, or publication authorization.

This review binds only `submission/checker/prototype/full-scope/statements/arxiv-2403.09103.lean`, SHA256 `6309d09d9a9a5debb143dd95c951a7d1e5540c388df820ede897a87211fdf74e`. I read the project instructions, this new source, the original PDF and TeX, the unchanged English statement, and the current accepted `DecoratedBrauerMatchingSet` translation. I did not rely on the earlier band-restricted prototype's acceptance or inspect private native reviewer drafts. No compiler was run.

## Complete input scope

The data definition at lines 31–51 retains the original Definitions 2.1–2.2 (PDF pp.4–5; TeX lines358–385): arbitrary field of characteristic different from two, associative unital K-algebra, finite dimension, internal Z/2 grading compatible with multiplication, even trace, nondegenerate trace pairing, graded trace symmetry, even K-linear involutive super anti-automorphism, and trace compatibility. It imposes no commutativity, division-algebra, complex-only, or purely-even restriction.

`Conjecture44` (lines499–509) quantifies arbitrary field/algebra universes and both basis-index universes, actual full bases of both ±1 involution eigenspaces, homogeneity of every basis vector, and every natural boundary pair. The labels are not replaced by cocenter classes. The concrete C[S3] example is not built into this positive statement.

The family is top-level and universe-polymorphic. `main` at line713 explicitly names `Conjecture44.{0,0,0,0}`. This preserves all ordinary algebra/basis/boundary quantifiers at the registered universe and allows one exact Type-0 counterexample to refute the original mathematical universal claim. No every-universe ULift reconstruction is required.

## Actual source quotient and relations

Lines54–459 construct the typed raw diagram syntax and quotient by the intersection of every compatible setoid family containing the defining equations (lines386–401). Compatibility includes all constructors, hence vertical/horizontal and linear contexts. This is the least source congruence, not an arbitrary chosen category or evaluation kernel. The definition constructs quotient operations and proves descent, the defining equations and the least-relation equality criterion; it does not assume a faithful action.

I checked the complete relation list against source Definitions 3.1 and 3.7, including (3.1), (3.2), and (3.10)–(3.12). The two snakes and token cap-slide are primitive; cyclicity and bubble vanishing are not. Grading/projection equations and superinterchange encode the source supercategory structure. For bottom-to-top stacking, the superinterchange sign uses lower-left times upper-right parity, matching the source convention.

The ordinary teleporter and trace-left-dual construction are at lines59–69 and128–131. The bent term at lines132–137 places the dual below the cap and the starred basis token on the cup's left leg, consistent with the source's sideways endpoint expansion. At lines360–370, (3.10) is crossing then upper-left dot, minus lower-right dot then crossing. At lines371–381, (3.11) is cap after a left dot equals minus cap after a right dot. Token/dot commutation follows at lines382–385. No specialization parameter or relation (3.3) is imposed.

`hasLinearStructure`/`isBasis` (lines 476–488) tie zero, addition and scalar action to the quotient's actual operations, then assert set independence and spanning. They do not allow unrelated convenient operations to substitute for the presentation. I found no cyclicity, zero membership, faithfulness or basis-failure assumption hidden in the definitions.

## Representatives and legal cuts: fresh check

The key source comparison is the normal-diagram paragraph before Definition 4.3 (PDF pp.19–20; TeX lines2370–2400) and its placement rules (PDF p.21; TeX lines2470–2481).

- `Representative` (lines588–590) is **only** a connected `NormalWord`. There is no band, cut, normalization or bubble-placement input restriction.
- The component-labelled normal-word conditions (lines510–566) implement a perfect endpoint matching, no closed component, at most one critical point per component, no self-crossing and at most one crossing per pair. Caps apply to bottom-bottom components and cups to top-top components. Labels cannot enter except through connected initial wires or permitted cups.
- `Cut` (lines591–595) separately factors that same word and records the intermediate wire list. It does not replace the chosen word by a normalized one.
- `Fits` (lines596–598) applies the height condition only for a **nonempty** chain. `Decorations` carries an actual cut plus its proof, rather than assuming every word has such a cut.
- `withoutBubbles` (lines606–610) uses the always-available final cut. Thus every admitted representative retains its empty-chain decorated members, even if no cut can fit a nonempty chain.

The height predicate named `InBand` now has a different, genuinely pairwise meaning (lines584–587): every cup/cap pair lies on opposite sides of the row, allowing either vertical orientation. This is a literal undirected strict-betweenness reading of the printed rule; it does not impose the extra convention “all caps below, all cups above.” Since a cut is between tiles, opposite sides give strictness. Membership rather than occurrence indices is adequate for bends here: normality permits at most one bend for each component, so the same cup or cap tile cannot appear on both sides as repeated occurrences.

Read-only case analysis of these definitions confirms:

| Underlying word / chain | Result |
|---|---|
| Cup below cap, cut between them | Allowed: the first disjunct of the pairwise predicate applies. |
| Cap below cup, cut between them | Allowed: the other disjunct applies. |
| A cup and cap both on one side | Nonempty chain rejected at that cut. |
| No cups, or no caps | Pairwise predicate vacuous; no additional directional bound is silently inserted. |
| Empty chain | Fits is vacuous regardless of bends; the word remains admitted. |
| A normal word with no common legal nonempty-chain cut | Representative remains admitted; only the nonempty-chain decorations requiring such a cut are absent. |

For example, at (2,2), the matching with bottom pair (0,1) and top pair (2,3) admits the word that first creates the top component to the right and then caps the bottom component on the left. It has no crossing or repeated bend. The cut between its cup and cap satisfies the new first disjunct. This is the reverse ordering excluded by a directional band convention, and it is now retained. This paragraph is mathematical source inspection, not a new compiled test.

## Decorations, order and actual set

Bubble labels and dot parity are exactly the full-eigenspace choices of Definition 4.3 (lines567–575). Dots stack immediately above their token (lines646–649). Endpoint tests at lines667–676 put through-string tokens at the bottom, bottom-bottom tokens at the right endpoint, and top-top tokens at the left endpoint. Token rows give the stated boundary-height alignment. Lines681–682 insert the bubble row on the right at the chosen cut.

The fixed `Multiset.toList` convention (lines660–663) retains multiplicities and chooses an ordering of each bubble chain. The source explicitly permits imposing an order convention (PDF p.20). The code does not quotient morphisms by sign or discard zero-valued members. This review does not assert that all different order conventions give literally equal image sets; that is unnecessary for using a source-permitted fixed convention, and the singleton counterexample has no ordering ambiguity.

At lines702–704, the quantified complete representative family is geometric source data and the proposed D is **`Set.range (evaluate givenRepresentative)`**. The basis predicate tests `id` on that actual set. Equal-valued indexed drawings are therefore deduplicated, while an actual zero member remains a member. No indexed-family dependence shortcut has been substituted.

## Connection to the current accepted native definition

I independently compared the current translation files with the new candidate. The algebra-data and full presentation definition terms match exactly after only namespace qualification and explicit universe binders. The entire decorated-definition prefix through `evaluate` also matches the **current** accepted `DecoratedBrauerMatchingSet` type under those transformations. The companion JSON records the exact native type/value hashes and comparison results.

The current native interface takes `givenRepresentative` as input, returns a representative equal to that input, constructs `render = evaluate representative`, and constructs D as its range, with exact membership and all legal-cut/empty-chain membership fields. Its value uses the supplied family directly; no `existsBand` or canonical normalization is hidden there. The prototype's positive claim is therefore exactly the basis assertion for this same given-input rendered set. A checker-version connection can use the returned representative equality and image-membership fields; this review does not claim that connection compiled.

The input is one complete family, as in the source's instruction to fix one representative per matching. It is not a type of hypothetical realizations of a desired basis or zero theorem. To refute the universal claim, the proof must actually supply the complete (1,1) straight family and its concrete admissible member; it may not rely on vacuity of the representative type. A uniform canonical representative constructor for all matchings is not a premise of that refutation.

## Limits and disposition

No source-fidelity defect requiring a change to these bytes was found. The old band restriction is absent; the review does not inherit the old prototype's acceptance or receipts. The original full-eigenspace bubble-label issue remains the mathematical target, and has not been amended away in the generated statement.

Compilation, exact recursive-axiom audit, static/official checker decisions, human statement acceptance, and the actual internal counterexample proof are separate obligations. **No compilation result is asserted for this hash.** In particular an artifact from the earlier prototype would not certify these bytes. This review checks the layered combinatorial recipe against the printed conditions; it does not supply an additional general theorem about all smooth geometric drawings. No native source/state, statement source, or English manuscript was edited.
