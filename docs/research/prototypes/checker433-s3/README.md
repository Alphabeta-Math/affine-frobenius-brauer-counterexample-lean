# Lean 4.33.1 checker compatibility support

This is a version port of the already checked `../s3-eigenspaces/` helper. It is
checker compatibility support, not native endpoint credit or official checker
acceptance. All work is contained in this directory; the original helper,
native proofs, translations, state and checker sources/cache are unchanged.

## Exact scope and changes

The mathematical endpoint, every theorem, and the coefficient-comparison proof
method are preserved. `source.diff` is the complete source diff:

- `Mathlib.Basic.Complex.Basic` becomes `Mathlib.Data.Complex.Basic`.
- The two conditional proof terms in the accepted data's grading field use
  `if_pos` and `if_neg` instead of the newer `ite_eq_left` and `ite_eq_right`.

The second change follows actual Lean 4.33.1 unknown-identifier diagnostics in
`attempt-1.log`; no other APIs were changed. In particular, inversion remains
complex-linear, the data retains the actual six permutations and group-algebra
basis, and the final endpoint statement is unchanged. Every declaration after
the data definition is byte-for-byte identical to the original checked source.

## Verified environment and artifacts

`checker-pins.json` records Lean 4.33.1 and mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, including all dependency pins from
`submission/checker/lake-manifest.json`. `environment-check.json` records the
actual Lean version, mathlib checkout revision and clean tracked-file status.
`lean-path.txt` uses only the pinned checker's existing cached upstream oleans;
there is no upstream rebuild or additional proof library.

`S3Eigenspaces.lean` compiles to the retained `S3Eigenspaces.olean`.
`attempt-2.log` is the full successful compiler output, with its exact command
and zero exit status in the adjacent files. The separate `AxiomAudit.lean`
imports that compiled artifact and runs recursive `#print axioms` for all 14 checked declarations,
including the data. Its full output, command and exit
status are `recursive-axioms.log`, `audit-command.json`, and
`audit-exit-code.txt`. Only `propext`, `Classical.choice`, and `Quot.sound` are
permitted. `axiom-audit-result.json`, `receipt.json` and `SHA256SUMS` bind the
actual final artifacts and verification evidence. Failed diagnostic output is
retained and is not evidence of successful verification.

## Reuse and replay

`support-snippet.lean.txt` preserves the checked namespace, without duplicating
the root data supplier. The proof expression is in `proof-expression.lean.txt`.
Adoption must compile and audit the actual consuming module and follow its
applicable proof-link protocol. This helper grants no workflow or checker
acceptance by itself.

From the project root, run:

```sh
python3 docs/research/prototypes/checker433-s3/reproduce.py
```

Both compiler commands use `-j1`, the existing project resource slice
`leanworkflow-f8952ffa841e1be6.slice`, and nonblocking acquisition of the shared
project flock. Exit 75 means the slot is busy: yield to native workers and
retry later. No compiler request is queued. `audit-busy-exit-code.txt` records
the initial audit attempt yielding this way.
