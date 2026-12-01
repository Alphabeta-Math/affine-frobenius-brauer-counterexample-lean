# Presentation compatibility support

This addendum records the checker-version port of the verified native
`BrauerCounterexample/AffineFrobeniusBrauerPresentation.lean`, including the
entire `DiagramOperations` and `RuleProjection` support. It uses the already
ported `SymmetricInvolutiveFrobeniusData`. The existing six-module `receipt.json`,
`SHA256SUMS`, README and successful logs remain historical evidence and are
unchanged; the presentation has its own receipt and hash manifest.

This is checker compatibility support only. It grants no native proof credit,
no official checker acceptance, and no final-disproof status. Pending closure
work is excluded and has not been compiled as part of this port.

## Source and mathematical scope

The presentation retains the native boundary-checked W-tree constructors,
source relation inventory, least compatible family of setoids, quotient
operations, representative/defining-equation certificates, homogeneous basis
and trace-left-dual construction. All generic rule projection proofs are
retained, including structural and linear laws, superinterchange, snake rules,
token laws, and affine dot/teleporter laws. No quotient or equation is replaced
by an evaluation model, and no assumption or conclusion is weakened.

`docs/provenance/presentation/native-snapshot/` contains the exact verified
native source, full successful native compile receipt, audit script, build
output, and recursive axiom output. `native-snapshot.json` binds these to the
native `state.proved` hash and native compiled artifact hash, as well as to the
already verified checker Frobenius supplier.

`statement-value-binding.json` checks the accepted translation. The native and
checker source are byte-identical; the type matches the accepted type after
whitespace removal, and the value matches after removing whitespace and the
native source's one outer pair of parentheses. The source diff is therefore
empty. No API or import edits are required for this module.

## Compilation and recursive audit

The source is `BrauerCounterexample/AffineFrobeniusBrauerPresentation.lean`;
its actual checker artifact is
`out/BrauerCounterexample/AffineFrobeniusBrauerPresentation.olean`.
`PresentationAxiomAudit.lean` separately imports that artifact and recursively
runs `#print axioms` on the endpoint and all 68 explicit public helper/data
declarations. The full inventory is `audited-declarations.json` under the
presentation provenance directory. The audit permits only `propext`,
`Classical.choice`, and `Quot.sound`.

Exact commands are in `commands/AffineFrobeniusBrauerPresentation.json` and
`commands/PresentationAxiomAudit.json`; complete combined outputs, exit codes
and lock-yield counts are in their `logs/` attempt files.
`presentation-receipt.json` and `PRESENTATION_SHA256SUMS` bind the final source,
artifact, audit, native snapshot, source diff, command logs and pins.

The environment remains Lean 4.33.1/mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. The established checker-only output
and cache search path from `docs/provenance/lean-path.txt` is reused unchanged.
No native 4.36 artifact, upstream rebuild, or additional proof library is used.

To replay from this directory:

```sh
python3 compile-presentation.py
```

The runner compiles one target at a time with `-j1`, the shared project slice
and nonblocking shared flock. Busy acquisitions launch no compiler and yield
to native work; it also pauses between the source build and import-only audit.
Adoption still requires the actual consuming module and applicable proof-link
and submission processes to succeed.
