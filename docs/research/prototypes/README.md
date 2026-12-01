# Checked core prototype — optional support, no native proof credit

`PresentedCore.lean` compiled successfully with Lean 4.36.0-rc2 and Mathlib 65d730f7150f21fdfa32f3e73a3f549c1f96a0e9. The actual generated `PresentedCore.olean`, complete compiler output, and exact command/exit-code/hash receipt are retained alongside it. Every compilation used the shared project slot `/run/user/1000/leanworkflow-f8952ffa841e1be6.compile.lock` and `-j1`; no upstream source was rebuilt. The final compiler warning is stylistic (`letI` versus `let`), not a proof error.

The four public audited results depend only on `propext`, `Classical.choice`, and `Quot.sound`:

- `CategoryTheory.RawMonoidal.cup_slide` (line291): derived inside a concrete generated syntax-congruence quotient, **not** added as a relation;
- `.bubble_cyclic` (line300): derived from cap-slide, derived cup-slide, and interchange;
- `.linearized_commutator_zero` (line312): the cyclic bubble difference is zero in the free complex module on the core quotient hom-space;
- `.commutator_zero_in_every_further_quotient` (line319): this exact zero survives every further module-relation quotient.

`BrauerPrototype.cup_slide_of_cap_slide` (line255) is the short reusable generic helper. For a self-exact-pairing X, its premise is the **reversed** cap-mate equation `b ▷ X ≫ ε = X ◁ a ≫ ε`; the conclusion is `η ≫ a ▷ X = η ≫ X ◁ b`. The two snake identities are carried by `ExactPairing`. It uses the established `tensorRightHomEquiv` and coevaluation/mate theorems. In the source application choose b=a*, apply source cap-slide to a*, and use involutivity. This avoids an unproved symmetry/pivotal hypothesis.

## Precisely what the prototype presents

The object language has one strand object, tensor trees, and a formal unit. The morphism syntax has identities, structural coherence arrows, cap, cup, formal tokens, crossing, affine dot, composition, and tensor/whiskering. Formal tokens are pairs (a,p) with a an arbitrary label and p:Bool; star toggles p. The congruence `HomEquiv` has only structural monoidal relations, two snake relations, and the cap-token slide as non-structural constructors. It has **no cup-slide, cyclicity, bubble-zero, or faithfulness constructor**.

The tensor-tree representation was used to reuse Mathlib's already checked coherence implementation and avoid irrelevant Nat-index transport work. It is a prototype of the core syntactic bridge, not a replacement definition of the source's strict category. Mathlib category/monoidal instances are useful here because they allow reuse of the established mate equivalence that proves cup-slide.

## Missing full-endpoint connections

This is **not the full affine Frobenius Brauer category** and **not the S3 counterexample endpoint**. Specifically:

- Formal token labels still need their map to actual elements of C[S3], with p=false↦a and p=true↦a*. Token complex linearity, token algebra multiplication/unit, and crossing naturality have not been imposed or proved for this core quotient.
- Full source crossing/Brauer relations and affine relations (3.10)–(3.12) have not been imposed. Crossing/dot generators are present but unrestricted. No cap-cup teleporter K equality was guessed.
- The four checked results do not construct the full contextual linear relation ideal, its exact source comparison, or the canonical map from this core into that full quotient. The last theorem is deliberately only a module-quotient persistence lemma; it does not assert arbitrary submodules define monoidal congruences.
- The C[S3] Frobenius hypotheses, complete eigenspace bases, actual β0(t-u) label-linearity calculation, exact D(1,1) image-set definition, zero-member witness, and final basis failure remain official native work.

The intended next connection is forward only: interpret these formal paired labels in the exact source presentation, prove the primitive core equations there from source cap-slide/snakes, and transport the derived equality. No injectivity or representation faithfulness is required. The source inclusion/quotient bridge must be made explicit before this helper can count toward that native endpoint.

## Attribution and evidence

The structural syntax and quotient category/monoidal code is adapted from `Mathlib/CategoryTheory/Monoidal/Free/Basic.lean` at the stated revision, originally copyright 2021 Markus Himmel, Apache 2.0. The source header preserves that attribution. The new core generators/relations and derived proofs are scratch research support. The original Mathlib file supplies the pattern; its thinness/coherence conclusion does not apply to this enriched quotient and is not claimed.

Source SHA256: `6dbe97f9c4fb74460d97b8cf8a59a5a0bec03083aa897bb0a74f6cce1aa1efdb`.

Actual olean SHA256: `95ce909e09c17c2e19be84e0c21f05c94068f55c895cbcc154ca7cb4fc0505f0`.

The exact file copy under this directory has the same hash as the checked scratch source. The artifact was generated from the scratch path recorded in the receipt. No native endpoint, proof registry, or workflow state was changed.
