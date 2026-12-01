# Focused decorated-set fidelity audit

Date: 2 December 2026. This is a read-only research comparison, not a native translation verdict or proof receipt. No native reviewer outputs were read, and no reviewer was contacted. No English, translation, proof, or native state file was changed.

## Exact object examined

The newest translator evidence whose `context.item.id` is exactly `DecoratedBrauerMatchingSet` was:

- `evidence/translator-63b87a72-5cfd-40e5-9eb2-1c1222d8d80b.json`
- Evidence SHA-256: `3909d48091b7f32525e6373b4a053b68efc0d36ee4390976e5c1a4efabd821a1`
- Answer `type` UTF-8 SHA-256: `ecd781cad129e38efd1c1477125f100c58eb2ea772f538521cd709771a216620`
- Answer `value` UTF-8 SHA-256: `1abaf8d20d9fc915406e9cf1a54ec213e5957d44b61d2fd6b857925a5f302351`

The corresponding readable artifact is `evidence/agent-work/translator-36fbb505-e4e1-48d2-bb9b-d2d39f7e2650/Check.lean`. Important locators are `Representative` at line 71, `Decorations` at line 97, `bubbleRow` at line 147, endpoint marks at lines 154–164, interpretation at lines 165–169, and `Set.range evaluate` at lines 198–201. The type, value and source rationale were read completely. The comparator is original arXiv:2403.09103v2, the Brauer-diagram paragraph on pp. 19–20 and Definition 4.3 with its continuation on pp. 20–21, together with English §1. The original PDF has SHA-256 `ce3f4d1b6e943fe75c2a9afc9d4fce56846d7bbe5e40e31f922d3866695c86f7`.

## Disposition

The component-labelled matching words and endpoint decorations pass the focused comparison. The actual `(1,1)` singleton-bubble witness remains faithful and sound. I found no independently established counterexample showing that the complete evaluated Lean range differs from every permissible interpretation of the source's global family.

However, the translator answer alone does **not** establish exact global family fidelity in the general super case. Its treatment of all list orders needs a precise connection to the source's simultaneous “up to permutation” and sign conventions. The selected-word height issue is a real limitation of the encoding, demonstrated below, but it is not by itself a confirmed translation defect because the literal source height condition has the same limitation for an unrearranged drawing. These are two distinct matters. They must not be reported as new confirmed defects in the original article.

For a claim of an exact full formal conjecture, resolve the global sign/order interpretation or provide its equivalence argument. Acceptance of the concrete `(1,1)` witness does not itself prove equality of the full families for every grading and representative. The recommended minimal resolution is the source-permitted fixed chain-order convention described below; no new countermodel or new claim about the original paper is required.

## Matching words and geometry

The following aspects agree with the source:

1. A fixed-point-free involution on the `r+s` ordered endpoints encodes exactly a perfect matching. Choosing the smaller endpoint as a component name is harmless bookkeeping.
2. A cut records the left-to-right component labels on wires. A crossing swaps adjacent distinct component labels. A cap removes the two wires of one bottom-bottom component; a cup creates the two wires of one top-top component.
3. `connects` enforces the cut-by-cut wiring. The bend count is at most one per component, and the crossing count is at most one per pair of components. Equal-component crossings are forbidden. Thus the source's no-self-crossing, at-most-one-critical-point, and at-most-one-crossing-per-pair conditions are represented. Initial component labels and the allowed cup labels also prevent unrelated component names from entering a connected word.
4. The word has no token or affine-dot constructors. Tokens and dots are supplied separately, as required for the underlying Brauer representative.

This comparison does not constitute a compiled theorem that every geometric source drawing has such a word and conversely. The ordinary slicing of a finite generic string diagram supplies the intended mathematical connection; the answer does not include a formal completeness/equivalence lemma for a separately defined geometric syntax.

## Endpoint marks and interpretation

The endpoint tests are correct:

- A bottom endpoint is marked when its partner is on the top, or when it is the right endpoint of a bottom-bottom pair.
- A top endpoint is marked when it is the left endpoint of a top-top pair.
- Therefore each component receives exactly one mark, at precisely the source-prescribed endpoint. The through-string mark is at its bottom endpoint.
- All lower marks are placed before every tile and all upper marks after every tile. Their tensor rows put the boundary tokens at a common height. `tokenWithDots` stacks the token below its dot power.
- `bubbleMorphism` is the cup, right token-with-dots, then cap, and `bubbleRow` tensors these to the right of the middle wires. The bubble tokens share the row height.
- Taking the evaluated range really produces a set of morphisms in the source quotient used by the translator; it does not leave an indexed family of formal drawings. Identical evaluated morphisms collapse. This is essential for the already accepted English distinction between duplicate drawings and an actual zero member.

This audit did not independently re-audit the entire `AffineFrobeniusBrauerPresentation` quotient. Its previously supplied source presentation is an input here; this audit checks how the diagram-set definition uses it.

## Bubble order in the super case

Source locator: Definition 4.3, p. 20, after the admissible-bubble display. The source first treats chains up to permutation, then derives the super sign for a swap and says ordering conventions could eliminate the signs. It does not specify such a convention explicitly.

The code uses `List Bubble` with **every** left-to-right order and then takes the range of evaluation. It does not choose one list per permutation class. For two odd bubble morphisms `u,v`, the presentation's superinterchange gives

    render [u,v] = - render [v,u].

If that product is nonzero, the all-lists image includes two distinct opposite vectors. A family choosing one ordering for each unordered chain instead includes one of those vectors. Ordinary set deduplication identifies equal morphisms; it does not identify a nonzero vector with its negative. Thus “the quotient retains signs” is not, by itself, a proof that these two set definitions coincide or have equivalent basis claims.

There are two readings to distinguish:

- If the source's set means literally the values of every allowed ordered drawing, `List` followed by `Set.range` implements that reading.
- If “up to permutation” means one arbitrarily chosen ordered representative per chain, as in the usual sign-insensitive description of a super basis, the code ranges over more order choices. One must specify the choice or prove an appropriate equivalence of the intended claims.

The source wording alone does not settle this tension. I have not proved a nonzero odd-bubble product in the actual presented category during this bounded audit, so I do not upgrade this conditional distinction to a demonstrated inequality of concrete source and Lean ranges. Nor does this concern affect purely even labels: swaps there have sign +1, so all list orders evaluate equally. The C[S3] counterexample and its singleton chain are entirely in that safe case.

Smallest fidelity-preserving resolution: use the ordering convention expressly permitted by the source. Fix once a representative list for each finite multiset of admissible bubbles, or fix a sorting order, and evaluate only those chosen lists. Concretely, one can choose

    chainRepresentative : (M : Multiset Bubble) ->
      {l : List Bubble // the multiset of l equals M}.

An arbitrary fixed classical choice suffices; no order or finiteness hypothesis on the basis index types is needed. The type may instead use a canonical selected list from each list-permutation quotient. The source calls a chain a set colloquially, but its polynomial even-bubble powers require retaining multiplicities; the multiset/list-permutation interpretation records those multiplicities rather than discarding repeated even bubbles.

This is a permitted presentation convention, not a restriction on the ground field, grading, algebra, involution, bases, number of dots, boundary sizes or bubble multiplicities. It admits every unordered chain once, with its full multiplicities; it merely fixes the sign attached to its drawing. The singleton C[S3] witness has the same unique list and remains unchanged. No proof of equality between the current all-list image and this image is needed if the definition directly adopts the source-permitted convention.

Do not simply quotient evaluated morphisms by `f ~ -f`, which would change the vector-space target. Any claim that the current all-list basis proposition is equivalent to the chosen-order proposition would need its own argument; it is not supplied by the translator value, which only constructs a range. Adopting the explicit convention is cleaner than making that unnecessary equivalence claim.

## Bubble height and a concrete selected word

Source locator: the Brauer-diagram conditions on pp. 19–20 impose no explicit global order of critical points on different strings. The last placement bullet of Definition 4.3, p. 21, puts bubbles strictly between the cups and caps.

The Lean split requires no cup in its prefix and no cap in its suffix whenever the bubble list is nonempty. That is exactly “all caps before the bubble row, all cups after it” for the **selected** tile word.

Here is an explicit legal representative with no such split. Set `r=s=2`, use matching pairs `{0,1}` and `{2,3}`, and name the components `0` and `2`. Then

    bottom = [0,0],      top = [2,2].

Take these two tiles in this order:

1. Cup for component `2`, with left context `[]` and right context `[0,0]`: it takes `[0,0]` to `[2,2,0,0]`.
2. Cap for component `0`, with left context `[2,2]` and right context `[]`: it takes `[2,2,0,0]` to `[2,2]`.

Both tiles satisfy `allowedTile`; each component bends once; there are no crossings. Hence this is a permitted `Representative`. A cut before the cup leaves the cap in the suffix; a cut between them has a cup in the prefix and cap in the suffix; a cut after them has a cup in the prefix. Every cut therefore fails for a nonempty bubble list.

The disjoint cup and cap can instead be layered cap first, cup second, with the same matching and the same dot-free morphism by even interchange. That word permits every bubble chain in its middle band. The code does not identify these two representative words before forming `Decorations`, and the translator answer contains no theorem that the evaluated decorated ranges are independent of this layering choice.

This establishes selected-word dependence of **admitted decoration syntax**, not an independently proved mismatch with the source. If the source height condition is applied literally to the fixed drawing before any interchange, that drawing also lacks a common bubble band, so the exclusion agrees. If source diagrams are considered after freely rearranging disjoint even operations, the code needs to allow those re-layerings, or prove it may normalize the representative before applying the split.

Smallest fidelity-preserving resolution under the latter reading: allow a word related to the selected word by disjoint even interchange when choosing a cut, with an equality-of-interpretations proof. Alternatively, choose cap-before-cup representatives and prove this choice yields the source family; merely restricting the representative quantifier without that connection is not automatically statement preserving. No need to change the original conjecture or add a new mathematical conclusion arises from this encoding issue.

## The `(1,1)` witness

At `r=s=1` the matching has one through component. A legal representative cannot contain a cap or cup: there is no bottom-bottom or top-top component. It cannot cross distinct components because there is only one. Thus its word is empty, its middle cut exists, its mandatory token is correctly placed at the bottom, and a singleton admissible bubble is admitted. There is no bubble-permutation ambiguity for a singleton. The internally zero C[S3] bubble therefore remains an actual zero member in both the source definition and this encoding.

That witness is enough for the mathematical refutation once the formal universal statement is faithfully connected to the original. It does not by itself establish a global equivalence between different general-super diagram-family encodings.

## Limits and next connection

No native review verdicts, proof credit, or engine acceptance states were inspected or altered. No conclusion was drawn from agreement with another reviewer. No new original-paper defect is asserted beyond the independently confirmed Conjecture 4.4 counterexample. The result of this focused audit is: local witness fidelity passes; most combinatorial conventions match; choose one representative list per chain to make the source-permitted sign convention explicit. The cup/cap word example is a documented interpretation limit, not a confirmed defect or an independently required mathematical repair.

Recommended native scope: revise the `DecoratedBrauerMatchingSet` translation to adopt that fixed chain representative, retain its original English endpoint and exact source locator, and send the revised endpoint through its ordinary two independent native translation reviews. Rebind/re-elaborate affected dependent endpoint artifacts as the native driver requires. The algebra-data, group arithmetic, source-presentation and independent English reviews need not be reopened merely for this sign convention. This research note grants no native acceptance and recommends no manual state edit. If a native reviewer identifies a separate concrete defect, handle that through the existing native route rather than treating this note as its adjudication.
