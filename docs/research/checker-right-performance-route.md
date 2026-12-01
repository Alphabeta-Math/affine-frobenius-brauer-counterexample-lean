# Source-only performance route for the checker RightTokenClosure port

No compiler, profiler or process-control call was made for this scout. The running original 4.33 check, its source/evidence, and the compiler slot were untouched. This is a static contingency plan, not a measured hotspot or new proof credit.

## Evidence and scope

Inspected sources:

- `submission/checker/algebra-port/BrauerCounterexample/RightTokenClosure.lean`, SHA256 `9afa27e3bf479e6b2b02c3fe62a478d995ebd356269c64b35f5626ba3fe9d936`;
- its immutable native snapshot under `docs/provenance/right-token-closure/native-snapshot/RightTokenClosure.lean`, SHA256 `29061495ebb12edd30382108c34902eabe66a113a99603bdde49c51b0ce6239f`;
- native receipt `evidence/RightTokenClosure-compile.json` and the snapshot/binding receipts;
- `algebra-port/BrauerCounterexample/AffineFrobeniusBrauerPresentation.lean`, especially `DiagramOperations` and `RuleProjection`.

The native source hash matches its successful receipt, which records build exit 0 and only `propext`, `Classical.choice`, `Quot.sound` for RightTokenClosure. A direct source comparison confirms the checker port changes only `ite_eq_right` to `if_neg` at line355. The public statements and proof method are otherwise unchanged. The receipt establishes success, not timing: the approximately 2m10 native timing and approximately 10m CPU/2.1GiB checker observation are supervisory observations supplied with this task. The checker log inspected was empty; that supplies no declaration-level localization and no evidence of an error, missing instance, or mathematical defect.

Let the existing 15-minute bounded attempt finish. If it succeeds, reuse the verified source and artifact; a slow but successful port is preferable to an unmotivated parallel rewrite. No additional run is recommended merely to collect a nicer timing.

## Where the source is already well staged

1. Lines43–181 prove the bend/cup-slide calculation over an abstract `DiagramOperations` carrier and explicitly derived even laws. The source presentation is not yet substituted here.
2. `SourceFamilies` (207–309) packages 25 actual fixed-index rule identities. `member_of_rule` (183–188) and the presentation's corresponding API (118–126) avoid a search through the rule inventory: an exact index and a supplied certificate yield membership.
3. `sourceRelations_of_families` (337–430) proves closure properties over abstract Raw/Hom and a `RuleProjection`. It derives the even laws, applies cap-slide to the involuted label, proves cup-slide by the existing bends, and handles dot powers by induction.
4. `sourceRelations_from_certificates` (437–575) builds `RuleProjection` from the presentation's descent/validity/surjectivity certificates while Hom remains a parameter.
5. The concrete source presentation is inserted only by `RightTokenClosure_sourceRelations` (584–643). The final registered definition (645–723) packages that theorem.

The P API is substantial and already appropriate: `RuleProjection` (presentation file71–91) has surjectivity, relation validity and operation-map fields; its `identity_stack`, `stack_assoc`, `tensor_assoc`, `odd_*`, `superinterchange`, `snake_*`, `token_*` methods transport the exact raw equations. Retain this reuse. Do not replace these proved links by assumed laws or an easier model.

## Static hypotheses and the smallest contingency changes

These are **hypotheses**, not diagnoses. Each should be tried only if development profiling points to the corresponding command.

### A. Concrete final certificate instantiation (first place to inspect)

At lines637–643, a single `exact sourceRelations_from_certificates ...` supplies three presentation certificates and an anonymous 25-field tuple of `rfl`s. Here the metavariables for Raw, the rule list, the quotient and the operation family must agree with the actual `presentation.1` and its long dependent type. `SourceFamilies` looks up indices through 55. Repeated definitional comparison at this boundary is a plausible cost; it is not established by the empty log.

A minimal method-preserving staging change is to make the final certificate tuple its own goal:

```lean
refine RightTokenClosure.sourceRelations_from_certificates K A F purelyEven
  (Hom := Hom) (diagram := fun {_} t => Quotient.mk _ t) apply
  ?descent ?valid ?surj ?checks
· exact presentation.2.down.1
· exact presentation.2.down.2.1
· exact presentation.2.down.2.2.2.1
· -- construct the now-known SourceFamilies record by named fields,
  -- retaining exactly the original 25 reflexivity proofs
```

Use named fields or separate reflexivity goals so the expected record and its concrete rule list are fixed before each leaf is elaborated. This adds no premise or theorem and leaves the original computations unchanged. It might help elaborator sharing; it might also have negligible effect if kernel conversion dominates. It is not a checked patch here.

Another very small independent experiment is to synthesize that complete helper application into a local `have result := ...` first, then `exact result`, avoiding propagation of the entire expanded public conjunction as an expected type through the application. Try one staging change at a time, with exact public-type comparison afterward.

Only if those results justify it, extract the *same* concrete rule certificates into a named ordinary lemma with its full exact obligation, so its proof is checked once and reused. Do not introduce `opaque`, irreducibility attributes, admissions, or hypothetical SourceFamilies as a new public assumption. An ordinary proved helper is acceptable; whether it speeds checking remains to be measured.

### B. The operation-map record

If the slow command is `sourceRelations_from_certificates`, inspect its `have P : RuleProjection ...` at lines535–574. Each map field is already proved explicitly from descent with `Fin.cases`/function extensionality. Staging those existing fields as typed local facts, or small ordinary helper lemmas over the abstract operation/diagram inputs, can separate computed arity/SortOf comparisons. Retain the same 14 RuleProjection fields and their exact derivations. No source axiom or category assumption changes.

### C. Presentation/Hom expected-type pressure

The public theorem and definition both recover Hom via `type_of% (zero b)` (lines591,652), then repeat the operation aliases and long closure conjunction. There is no evidence that `type_of%` itself is the expensive command. The reasonable staging target is the **boundary between the abstract result and the concrete presentation**, rather than duplicating this carrier through more large explicit types. Keep Raw/Hom/op as parameters in intermediate lemmas and substitute the actual quotient once. Do not seal or change the presentation, add attributes, replace the carrier by an isomorphic easier model, or change the reviewed public endpoint.

The source's tensor notation currently uses `without_expected_type` at lines40–41. Parsed-syntax normalization is owned separately by brauer_independent. This scout does not propose a competing text rewrite. Such normalization is an elaboration change with the same intended term, and its performance effect must be checked rather than assumed.

## Minimal diagnostic plan if the original attempt times out

The next development call should answer a question, not repeat the same 15-minute run blindly:

1. Preserve the original source/command/log/timeout receipt. In a separate development copy, add phase markers after imports, before/after `sourceRelations_of_families`, before/after `sourceRelations_from_certificates`, before/after the public sourceRelations theorem, and after the final definition.
2. Enable development-only Lean 4.33 profiling for the suspected command. The actual pinned source registers `profiler`/`profiler.threshold` in `Lean/Util/Profile.lean:16–34`; `trace.profiler` and its threshold/output options exist in `Lean/Util/Trace.lean:175–198`. Use bounded targeted profiling rather than a global isDefEq or synthInstance trace, which can swamp output. Remove every diagnostic directive/option from submitted proof support.
3. Distinguish elaboration/kernel checking from export/serialization: reaching the final marker before a stall would shift attention to module export, not the SourceFamilies application. Lean 4.33's `Lean/Util/CollectAxioms.lean` explicitly precomputes module-local axiom data during export. The present build source does not contain a `#print axioms` command; the audit is a separate file/run.
4. If the phase/profile identifies A or B, make one small staging change and run only the necessary checked closure under the existing shared slice/slot and bounded policy. Compare the exact public statements and recursive axioms. No upstream rebuild and no inference of improvement merely from lower transient RSS.

## Is an undotted-only site support closure sound?

**Yes, logically.** The official disproof uses n=0: token linearity, multiplication, cap-slide, the derived cup-slide, even interchange, and the internal commutator calculation. It does not need arbitrary-dot induction, all-n cyclicity, or the universal cocenter factorization theorem. The SAME full positive Conjecture44 can be refuted by that exact undotted witness. All 15 native English endpoints must still be proved in the native project; this site-specific support specialization does not change or delete them.

However specialization is not automatically a performance cure. The abstract `EvenDiagramLaws`/bend proofs already have no dot field. An n=0 support extraction can reuse these exact verified declarations and remove odd-dot/dot-token certificates and dotPower induction, but it still needs the actual presentation/quotient bridge and token-cap rule at index 52. Closure linearity also needs the existing P stack/tensor linearity methods. If the concrete final carrier/rule conversion dominates, merely changing ∀n to n=0 may save little.

Therefore prefer the original port if it succeeds, and the measured small staging repair if that preserves the full reusable proof efficiently. If profiling instead shows the general dot/cocenter closure is the material cost, a provenance-preserving source extraction of the already verified undotted dependency closure is principled. Keep generic K/A/Hom inputs until the final concrete specialization, preserve the actual D renderer and membership, and recheck the extracted support under 4.33. It must derive every retained law from the source certificates; a new assumed cyclicity/zero interface would be invalid. This is an available fallback, not a new proof authored or benchmarked by this scout.
