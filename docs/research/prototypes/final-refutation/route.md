# Final refutation assembly: source-only candidate

Status: **uncompiled optional support**, no native proof credit. No compiler has been queued for this task.

`FinalRefutationCandidate.lean` copies the exact reviewed `RefutationOfThePrintedUniversalConjecture` type from `state.json`; its type SHA-256 is `57280967120b487781b451e69ecf3013eab4f2e7bf919f45d281d7dee33a7c3d`. `source-receipt.json` binds the actual source suppliers and candidate bytes. The copied endpoint keeps the concrete full Frobenius/eigenbasis witness, actual D-set zero membership, both failures, and the negation of the complete Type-0 positive universal statement. No quantifier is narrowed.

The proof route uses:

1. `AllAlgebraAndBasisHypotheses.1` for F and its grading/trace/star identities; `.2.1` for bases of the full recorded inversion eigenspaces and their exact label ranges. A generic transport helper moves these bases along `hF.2.2 : F.2.2.1 = star`; its coercion lemma proves all algebra labels are unchanged. It assumes only equality, not basis failure or cyclicity.
2. `ThroughStringWitness.completeThroughStringFamily` from the verified Through supplier (source lines298–313). This constructs a complete legal representative family at (1,1), without requiring a new every-matching normalizer.
3. `DecoratedThroughStringWithZeroBubble F hF positive negative positiveRange negativeRange`. Its `.2.2` result is for every given complete family. For the selected family it provides `f ∈ D ∧ f = bare ∧ f = zero`. Equality transport gives the presented zero in the actual D set.
4. The existing checked `zeroInDecoratedSet` helper (copied unchanged, with original file binding) excludes the exact reviewed independence/basis predicates. Those predicates quantify over all additive/module structures agreeing with the presentation's zero/addition/scaling. The helper uses their zero agreement and `LinearIndepOn.ne_zero`; it does not assume a module structure or faithfulness.
5. The resulting existential witness contradicts `smallUniverseInstance` by specializing that full universal claim to the same C[S3], F, bases, homogeneous certificates, boundary(1,1), and family. The whole-positive native/public equality has already been checked separately under the official checker pins; this candidate does not import a public `main` or an assumed negation.

## Actual evidence and limits

The retained Through supplier is `evidence/agent-work/proof-main-cb7911a0-1ff6-451b-a9f9-5962c5e92401/symbolic/BrauerCounterexample/DecoratedThroughStringWithZeroBubble.lean`, SHA `4bcb604919781b8827567ce8bd93e095cc1e09bf70d328fe09f3852f22df3647`, with actual olean SHA `66ca96567b18eb346852e7c59fb2ff226e6b013b353ac12c0c5e4c7349777fad`. Its exported theorem and public family helper have actual compiler/fresh-import standard-three-axiom evidence retained by the native author. The candidate uses its public declaration rather than redoing geometry.

There is no mathematical gap in this assembly route: the remaining obligations are concrete Lean connections/elaboration. This candidate has **not** been parsed, elaborated, kernel-checked, exported, or axiom-audited. In particular, the transported-basis simplification and conversion between the RootThrough local result and the Refutation local `homOperations`/`decoratedSet` predicates are untested. Prior experience shows such concrete presentation conversion can be expensive. A generic helper should be preferred to unfolding P/Raw or adding new Hom/b annotations if a measured issue occurs. No elapsed-time or performance claim is inferred from source inspection.

Compile only after root authorization and native priority, with this directory on LEAN_PATH for the unchanged `ZeroInDecoratedSet` supplier copy, the actual native Through artifact path before any stale canonical artifact, the shared project lock, pinned Lean4.36/mathlib65d, one thread, the resource slice, a bounded initial call, and recursive standard-three-axiom audit. The native driver remains responsible for review and proof credit.
