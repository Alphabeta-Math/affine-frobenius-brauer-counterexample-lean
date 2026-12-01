# Elaboration diagnostic: exact supported repair and limits

Read-only diagnostic support, 2026-12-02. No native endpoint, plan, translation, proof registry, or worker source was changed. This is not a reviewer verdict or new proof credit. In particular, successful elaboration of a `Prop` definition is **not** a proof of that proposition.

## Supported result for AdmissibleUndottedBubbleVanishes

The native translator successfully checked its endpoint encoding in:

- `evidence/agent-work/translator-8c1aad2d-9760-405d-842c-7531da4f2ed6/Check.lean`;
- the adjacent `check.log` (also copied here as `native-success-check.log`);
- `evidence/translator-15b6fd55-a9d4-492e-b1b2-1be750a8d4f8.json`.

The actual successful log is:

```text
Imports loaded
Prerequisite signatures elaborated
'AdmissibleUndottedBubbleVanishes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The first marker follows imports. Between the first and second markers, the concrete S3 data and the full RightTokenClosure prerequisite signature are elaborated. The target definition and its recursive `#print axioms` command follow the second marker. Therefore **all three phases completed in this checked encoding**: imports, prerequisite/target elaboration, and recursive axiom collection. An absent marker in an earlier empty log cannot identify the failing phase without a reliable source/log pairing; do not infer it solely from the OOM event.

The successful encoding moves the difficult closure equality into a **generic local predicate**, before the concrete S3 lets:

```lean
let bubbleVanishes (K : Type) (A : Type) [Field K] [Ring A] [Algebra K A]
    (F : SymmetricInvolutiveFrobeniusData K A)
    (purelyEven : F.1 1 = ⊥) (a : A) : Prop :=
  let β := (RightTokenClosure K A F purelyEven).1
  let apply := (AffineFrobeniusBrauerPresentation K A F).1
  let zero := apply (.inr (.inl (.inl (0, 0)))) (fun j => Fin.elim0 j)
  β 0 a = zero
-- existing concrete S3 data and exact hypotheses follow
-- the final conjunct uses:
bubbleVanishes Complex A F purelyEven a
```

This is a let/lambda refactoring: beta/zeta reduction recovers the same equality using the same closure, actual presented quotient, zero operation, and concrete label. It adds no hypothesis, representation, faithfulness premise, quotient specialization, or new plan item. It allows the generic equality to elaborate before its concrete complex group-algebra instantiation. The exact supported recommendation for this endpoint is to retain/reuse the **already checked native encoding** above, not to re-author it or replace it with a new mathematical statement.

The initial `/tmp/lean-agent-IbANe9/Check.lean` read during this scout already contained this generic-predicate encoding; its directory was removed by normal native cleanup before a second read. No earlier failing inline-concrete source snapshot was preserved by this scout. Consequently the before/after conceptual explanation is not a measured attribution of the earlier OOM to one particular line or reduction. The supervising root supplied the earlier OOM event and the later successful native receipt; this report independently read the successful source and exact log.

## Exact presentation/signature observations

`AffineFrobeniusBrauerPresentation` has an approximately 20 KB accepted return-type expression, including the field/algebra/Frobenius-dependent chosen homogeneous basis, dual, finite index list, W-type syntax, inspection typing, least compatible setoid family, and quotient operations. `RightTokenClosure` recovers its carrier from `type_of% (zero b)` and defines all operations by projections from the same presentation. Repeated dependent reductions of that transparent expression are a plausible elaboration pressure point. **No completed isolation test establishes that as the sole cause.**

A generic K,A endpoint also exhausted memory, so a missing concrete S3 Fintype instance cannot be a universal explanation. Moreover the successful Admissible harness imports exactly the same six modules shown in its source and does **not** add `Mathlib.Data.Fintype.Perm`. That missing import was relevant to another eigenspace helper; it is not a supported repair for this closure harness.

The accepted CyclicTokenClosure reviewer harness at
`evidence/agent-work/reviewer-2-39a62204-aaf4-457e-8a01-1d2d4aba33a8/CheckEndpoint.lean`
ends with `#check cyclicTokenClosureEndpoint`, not `#print axioms`. Its successful definition/check evidence therefore does not, by itself, isolate the cost of recursive axiom traversal. The current Admissible success log *does* include the axiom report. Lean 4.36's actual `Lean/Util/CollectAxioms.lean` separately caches imported declaration axioms and traverses current declarations; it should not be treated as the same operation as type elaboration.

## Our single scoped probe: no elaboration result

A scratch copy of the generic TokenClosureFactors-type harness was prepared with one proposed local transparency change:

```lean
attribute [local irreducible] AffineFrobeniusBrauerPresentation
```

The full snapshot and candidate patch are retained here, with explicit phase markers. This changes elaborator transparency rather than the declared statement, but it remains an **unconfirmed candidate**, not the recommended repair. SymmetricInvolutiveFrobeniusData was deliberately left transparent because its carrier must reduce for the F projections.

Only one short diagnostic call was attempted, using `systemd-run --user --scope --quiet --slice=leanworkflow-f8952ffa841e1be6.slice`, the required shared compile-slot wrapper, exact Lean 4.36 binary, and `-j1`. A native job acquired the shared lock between the preliminary nonblocking availability check and the wrapper. The diagnostic's 30-second timeout expired while waiting for that lock. The log reports exit 124, user/system CPU 0.00 s and maximum launcher RSS 7992 KiB, with no import marker. It is **not a failed Lean elaboration, not an OOM, and not evidence for or against irreducible sealing**. No further compiler calls were queued after the native checked repair became available.

The generic TokenClosureFactors review remains native-owned and unresolved by this scout. If needed, its own caller can try the analogous type-preserving staging of the factorization proposition as a local predicate parameterized by abstract EndUnit/zero/add/scale/β, then instantiate it with the actual presentation operations. That is a possible isolation strategy, not a checked repair here. Do not change the endpoint scope or credit it on that basis.

`evidence.json` records exact source/log hashes and the bounded probe's limits. The successful result belongs to the native translator; this directory merely makes its small encoding strategy discoverable.
