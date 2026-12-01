# Given-representative interface draft — native review pending

The supervisor has reported the source-data interpretation faithful, citing original p.20's fixed complete representative set. This exact draft still awaits ordinary independent native endpoint reviews and grants no native approval or proof credit. No native state, accepted translation, worker file, proof, plan or English manuscript was changed, and no native proof-author private draft or reviewer verdict was read.

Concrete request: [decorated-set-given-representatives-request.json](decorated-set-given-representatives-request.json). Exact current baseline and replacement hashes: [decorated-set-given-representatives-provenance.json](decorated-set-given-representatives-provenance.json). The accepted original four-field translation is retained in [decorated-set-given-representatives-original.json](decorated-set-given-representatives-original.json); the full type/value difference is [decorated-set-given-representatives.diff](decorated-set-given-representatives.diff).

## Minimal change

Immediately before the existing final output, add:

```lean
∀ givenRepresentative : (∀ m : Matching, Representative m),
```

Retain the existing `Σ representative, Σ render, {D // ...}` result and every prior proof field, appending a final proof `representative = givenRepresentative` to the certificate conjunction. The value replaces its global `Classical.choice`/`decoratedBrauerMatchingSet_existsBand` block by `intro representative`, then returns this actual input family, its renderer, and its actual range, finishing the new equality certificate with `rfl`. Thus the renderer and actual D-value projections keep their layout. The output explicitly certifies that the supplied family was used; no model assumption is added.

The type before the new binder and all existing data and certificates are preserved, with only the final certificate conjunction extended. In particular, all of these remain intact:

- Field characteristic, associative unital algebra, finite-dimensional Frobenius data, even trace, grading, linear involution and all compatibility conditions.
- Both full homogeneous involution-eigenspace bases and all boundaries.
- Matching involutions, component tracking, `NormalWord` restrictions, certified band representatives and all permitted cuts.
- Endpoint token locations, token/dot order and multiplicities.
- Fixed `Multiset.toList` bubble order, actual source-quotient operations, range interpretation and all `atBand` membership certificates.

No cyclicity, zero membership, faithfulness, basis failure, hypothetical category model or desired conclusion is supplied as an input. There is no new axiom or placeholder. The sole removed obligation is the algorithm constructing a certified representative family at every boundary.

## Proposed source-data interpretation

Original arXiv:2403.09103v2 pp. 19–20 fixes a complete set of representatives of Brauer diagrams modulo their endpoint matching, before Definition 4.3 decorates those representatives. The proposed interface treats that geometric choice as the supplied source datum, with the exact normal-form and band properties certified in its type. It still constructs the renderer and actual morphism set itself. It does not substitute a representation or an arbitrary set for the source quotient.

On this interpretation, a constructor that works for every supplied certified family need not also implement a global matching-layout algorithm. The basis assertion then retains the source's arbitrary-choice scope by quantifying over every such family. This is also how the isolated checker registration prototype exposes the source choice. The supervisor has reported the source interpretation adjudicated faithful; independent native reviews must still examine this exact definition correction before it enters accepted state.

## Consumer adjustments if approved

Only two currently accepted endpoint types directly call this definition: `DecoratedThroughStringWithZeroBubble` and `RefutationOfThePrintedUniversalConjecture`.

For the actual witness, pass its certified family at boundary `(1,1)` after the final `1 1` arguments:

```lean
let D := DecoratedBrauerMatchingSet K A F ... 1 1 rep11
```

The family `rep11` concerns only the two endpoints of that boundary. Every fixed-point-free involution of `Fin 2` pairs them. Consequently both boundary component lists are `[0]`; the middle list `[0]` and empty lower/upper words certify the representative. Proving those finite endpoint identities and the empty-word certificates is the actual local construction needed by this witness. It requires neither `existsBand` at arbitrary boundaries nor an assumed zero-member certificate.

The universal helper can retain a schematic form like:

```lean
let decoratedSet ... r s :=
  fun reps => (DecoratedBrauerMatchingSet ... r s reps).2.2.1
```

Its positive universal conjecture must then quantify over `reps` in addition to the unchanged field/algebra/Frobenius/basis/boundary data. The concrete negative instance specializes this universal quantifier to `rep11`. Existential concrete witnesses and their zero/non-basis conclusions retain all existing algebra and basis conditions. The output `.2.2.1` projection remains unchanged because the existing `Σ representative` result was preserved.

The prior first two certificate accessors are unchanged. The former final distinguished-cut membership certificate is now the first member of a final pair, and its accessor gains `.1`; the new equality certificate is the second member of that pair. The D-value accessor `.2.2.1` is unchanged. These are necessary interface adjustments, not edits to private proof drafts. Their exact translations and dependent proof changes require the normal native route. No unrelated algebra, source-presentation or cyclicity statement needs to change just for this input parameter.

## Exact binding and verification limit

Baseline current accepted translation SHA-256 is `a8c1c6d1d1f4f083e3b287e833cc42d4acc18871f8b0b8858c6aa3b3a3e26f3f`, computed over compact UTF-8 JSON with ordered keys `type,value,source,sourceReason`. The exact updated request hash, and the hash of the earlier optional draft, are retained in the provenance JSON.

JSON syntax and preservation/removal assertions were checked locally. No compile was run: this draft only adds a supplied argument and an explicit reflexive output equality, while removing the unproved global construction block, and native compilation has priority. It is not a compiled replacement or an instruction to bypass native review.
