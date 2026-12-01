# D-dependent type correction drafts

These are unaccepted research drafts for ordinary native endpoint reviews **after** the exact given-family `DecoratedBrauerMatchingSet` correction. No native state, accepted translation, worker file, private proof draft or review verdict was accessed or changed beyond reading the two current accepted public translation records. No proof credit or compilation is claimed.

Requests:

- [decorated-through-given-representatives-request.json](decorated-through-given-representatives-request.json), for `DecoratedThroughStringWithZeroBubble`.
- [refutation-given-representatives-request.json](refutation-given-representatives-request.json), for `RefutationOfThePrintedUniversalConjecture`.

Both retain `value: null` and their original `source: article`. Exact four-field baseline/replacement hashes and request-file hashes are in [given-representatives-consumer-provenance.json](given-representatives-consumer-provenance.json). Each request also has a full original snapshot and type-only diff with the matching filename prefix.

## Exact geometry domain without a new supplier

Both types add the transparent local definition:

```lean
let representativeFamilyType {I : Type} {Output : I → Type}
    (_constructor : (i : I) → Output i) : Type := I
```

Applied to the proposed partially applied D constructor, this is definitionally its **actual certified representative-family input type**. It does not introduce a named external geometry declaration, a hypothetical family, or any additional assumption. These consumers already use Type-0 data, so this local extractor preserves that foundational scope. The full generic D interface and the separate registration family remain universe-polymorphic.

Every supplied family is passed directly to the actual D constructor. Its explicit last output certificate `representative = givenRepresentative` can transport the source syntax without unfolding the construction. The outer renderer and D-value projections remain unchanged; the old last `atBand` membership certificate gains a final `.1` projection because equality was appended after it. The new endpoint types themselves do not assume either certificate as a theorem hypothesis.

## Through-string endpoint

The generic `witnessStatement` and the concrete outer S3 staging remain. All actual F/trace/star/grading equalities, exact positive and negative basis-range hypotheses, pure-even/degree-zero data, and original conclusions remain.

The original unit-label and a-label existence conclusions stay **outside** the new representative quantifier. Only the final membership/bare-diagram/zero result is strengthened to hold for every certified complete `(1,1)` family supplied to D. This prevents an empty domain from vacuously removing the existing label-existence conclusions. No zero or desired geometric statement is assumed; completeness, band and normal-word requirements are exactly the D input certification.

## Refutation endpoint

The local positive proposition retains the `smallUniverseInstance` label, all Type-0 field/algebra/Frobenius/full homogeneous eigenbasis/boundary quantifiers, and the same actual quotient vector operations and set-basis predicate. It now universally quantifies **every** certified source representative family at each boundary, then applies the same given family to D.

The concrete existential retains the exact complex S3 algebra, identity trace, linear inversion, grading equalities and both full basis ranges. Inside it there is now an **existential certified complete `(1,1)` family**, followed by zero membership, nonindependence and nonbasis for its actual D set. This is an obligation to construct a family; it is not a conditional conclusion assuming one exists. The explicit existential prevents an empty choice type from furnishing a spurious refutation.

The actual local construction is the two-endpoint matching's empty-word family: every matching on `Fin 2` pairs its two endpoints, both component lists are `[0]`, and the middle `[0]` with empty lower/upper words satisfies the exact certification. That local finite construction remains a proof obligation; no all-matching/all-boundary `existsBand` or new hypothesis is inserted. Once constructed, the stronger all-choices through-string endpoint supplies its actual zero member. The universal negation specializes to this family. No every-universe `ULift` counterexample construction is added.

## Scope and verification

Original source justification is arXiv:2403.09103v2 p.20's fixed complete representative set before Definition 4.3, with the full basis claim on p.21. English Theorem 4.1 requires a concrete actual zero member and consequent full refutation, not an independent global matching-layout algorithm. The drafts retain the source quotient, full eigenbases, fixed `Multiset.toList` ordering and multiplicities; no scalar shadow, representation, cyclicity, zero, faithfulness or desired basis-failure hypothesis appears.

JSON structure, unchanged source/value fields, absence of new placeholders/axioms, and exact substitution assertions were checked. No Lean compile was run: the proposed D interface is not accepted yet, the local extractor is definitional, and native compilation has priority. Independent native reviews and subsequent proof compilation remain authoritative.
