# Minimal fixed-order translation request

Prepared from `evidence/translator-7fa192a2-a277-4d79-979f-56a16f8333a3.json`, the new band-repaired translator artifact. No native reviewer verdict was read. No state, accepted translation, worker file or English manuscript was edited.

The concrete native request is [decorated-set-fixed-bubble-order-request.json](decorated-set-fixed-bubble-order-request.json), containing only `id`, `translation`, and `reason`. Its exact baseline/replacement hashes are in [decorated-set-fixed-bubble-order-provenance.json](decorated-set-fixed-bubble-order-provenance.json); the type diff is [decorated-set-fixed-bubble-order.diff](decorated-set-fixed-bubble-order.diff).

Only the renderer's local bubble list changes:

```lean
let bubbles : _root_.List Bubble :=
  _root_.Multiset.toList (d.2.2.1 : _root_.Multiset Bubble)
```

`Multiset` is the quotient of lists by permutation, and pinned Mathlib's `Multiset.toList` chooses one representative list per class. This directly adopts the ordering convention expressly permitted by arXiv:2403.09103v2, Definition 4.3 p. 20. The actual Hom space is unchanged: there is no quotient identifying a vector with its negative.

The raw decoration field stays a list, so existing constructors and the new `atBand` membership proof field retain their types. Every raw list is rendered in the fixed order determined by its multiset. Every finite multiset remains represented, with its multiplicities. Pinned Mathlib `Mathlib/Data/Multiset/Basic.lean` supplies `coe_toList` (line 36), `toList_eq_nil` (line 40), and `toList_singleton` (line 58). Thus normalization preserves empty/nonempty status and the singleton witness. The sole placement test depending on bubbles concerns emptiness, so this correction does not affect the band construction.

All matching, normal-word, certified-band representative, full Frobenius and grading hypotheses, eigenbases, endpoint placements, dot counts, chosen cuts and actual-quotient range interpretation are preserved. The entire definition value is byte-for-byte unchanged, including the displayed Step 4 obligation `decoratedBrauerMatchingSet_existsBand`; its existence construction is not revised or re-proved here.

Baseline four-field translation SHA-256 is `46fa06d372a0432f58990087a1a5cf9877f81a93d0e5ec85b118f391fe8e39e4`, computed over compact UTF-8 JSON in the key order `type,value,source,sourceReason`. Baseline and replacement value SHA-256 are both `3f9d7bf5ef3135466e8e9c427dc0dc6b9e8d3530849e4d7f63fcc97ec4e70e55`.

This is an uncompiled research draft for ordinary native independent translation review after the current exact translation is saved. No new axiom, `sorry`, proof credit or acceptance is introduced. A separate full-definition compile was unnecessary for this one-line use of an existing pinned Mathlib definition; the native review/compile process remains authoritative, and the original local support obligation remains Step 4 work.
