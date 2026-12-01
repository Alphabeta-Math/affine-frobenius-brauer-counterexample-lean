# Checked S3 inversion eigenspaces: external support

This directory is support for the native proof author, not native endpoint credit.
`S3Eigenspaces.lean` contains the literal accepted type and value of
`ComplexS3GroupAlgebraData`, local coefficient-comparison lemmas, and the literal
accepted `InversionEigenspaceDescription` type as
`InversionEigenspaceDescription_checked`. `translation-binding.json` records
whitespace-only comparison of all three against the accepted translation JSONs.

The proof uses complex-linear inversion, not conjugate-linear inversion. It
checks that the six permutations are precisely `1,t,u,v,h,h⁻¹`, compares
coefficients on the inversion orbits, and reconstructs fixed and negative
vectors. It then proves both span equalities. The finite checks use `decide`
and kernel reduction; the source does not use `native_decide`, `sorry`, or custom
axioms. No mathematical gap remains in this helper endpoint.

## Adoption

The exact imports and the local heartbeat option are at the top of
`S3Eigenspaces.lean`. After importing the accepted data supplier, use
`support-snippet.lean.txt`, which is extracted verbatim from the checked namespace
and omits the duplicate root data definition. The endpoint proof expression is
in `proof-expression.lean.txt`:

```lean
by
  exact S3Eigenspaces.inversion_eigenspaces
```

The native workflow must adopt the snippet, compile and audit the actual native module, and verify its proof links through the native coordinator.
This directory does not alter its graph, translations, proof credit, or state.

## Verification and reproduction

Lean is pinned to `leanprover/lean4:v4.36.0-rc2`, and mathlib to
`65d730f7150f21fdfa32f3e73a3f549c1f96a0e9`. Compilation uses only existing cached
upstream oleans. `lean-path.txt` records the resolved Lake environment.
`attempt-3-command.json` records the complete successful compiler command;
`attempt-3.log` is its complete combined output, and the exit-code file is zero.
`S3Eigenspaces.olean` is the resulting compiled artifact.

`AxiomAudit.lean` imports that artifact and invokes Lean's recursive
`#print axioms` on the data and every public proof/helper used here.
`audit-command.json`, `recursive-axioms.log`, and `audit-exit-code.txt` preserve
that separate compiler call. Only `propext`, `Classical.choice`, and `Quot.sound`
are permitted. Failed attempts are retained transparently as diagnostics; their
`sorryAx` output is not verification evidence.

Run `python3 docs/research/prototypes/s3-eigenspaces/reproduce.py` from the
project root to repeat the two successful commands serially. Every compiler
call uses `-j1`, the shared project flock, and the required resource slice
`leanworkflow-f8952ffa841e1be6.slice`. It performs no upstream rebuild.
`SHA256SUMS` and `receipt.json` bind the final source, compiled artifact, logs,
and accepted translation files.
