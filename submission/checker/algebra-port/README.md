# Checker-version algebra support

This directory ports exactly six already verified native algebra modules to the
clean pinned checker environment: Lean 4.33.1 and mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. All six source modules have compiled
here, and a separate import-only recursive audit of all six endpoint declarations
passes using only `propext`, `Classical.choice`, and `Quot.sound`.

This is compatibility support for the later site proof. It is not the final
diagrammatic disproof, native proof credit, or official checker acceptance.
The owner RegularInduction module and all presentation/closure work are excluded.
No native source, translation, state, original helper, or checker upstream source
or cache was modified. No upstream rebuild or additional proof library was used.

## Scope, proof methods, and exact statements

| Module | Preserved construction or proof method |
| --- | --- |
| `ComplexS3GroupAlgebraData` | Actual standard group basis, identity coefficient trace, complex-linear inversion, and purely even grading. |
| `SymmetricInvolutiveFrobeniusData` | The reviewed dependent-sum encoding of every Frobenius and involution hypothesis. |
| `FiniteGroupAlgebraIdentityTrace` | Finite group basis; associativity and symmetry of the identity coefficient pairing; nondegeneracy by inverse basis tests. |
| `InversionEigenspaceDescription` | The six-permutation coefficient comparison and coordinate reconstruction. |
| `GroupBasisTraceDuality` | Exact inverse group-basis trace pairing and the registered finite-group trace result. |
| `AllAlgebraAndBasisHypotheses` | Purely even Frobenius data; inverse eigenspace coordinates and explicit change of basis; nonzero fixed commutator and its two products. |

`docs/provenance/statement-binding.json` confirms that every port endpoint type
is byte-identical to its native source type and whitespace-identical to its
accepted translation. No hypothesis or conclusion was weakened.

The complete source diffs are `docs/provenance/NAME.diff`. Changes are limited to:

- `ComplexS3GroupAlgebraData`: the older `Mathlib.Data.Complex.Basic` import and
  `if_pos`/`if_neg` in place of `ite_eq_left`/`ite_eq_right`.
- `AllAlgebraAndBasisHypotheses`: the same conditional theorem-name substitutions.
- The other four files are byte-identical to their native snapshots.

These API changes reuse the actual Lean 4.33.1 diagnostics and successful port in
`docs/research/prototypes/checker433-s3/`, whose receipt hash is recorded in the
checker pin file. In particular, all coefficient proofs retain complex-linear
inversion. No new proof argument was substituted.

## Native evidence snapshot

`docs/provenance/native-snapshot.json` binds each copied native source to its
actual `state.proved` source hash, successful native compile receipt, native
compiled artifact hash, axiom-check script hash, and recursive axiom-output hash.
The original native sources, full successful receipts, audit scripts and audit
outputs are copied under `docs/provenance/native-snapshot/`. Native 4.36 oleans
are recorded by hash for provenance and are never imported into this port.
`native-inputs-preserved.json` confirms the six source, receipt and proved bindings
still matched after this port was completed.

## Checker artifacts and replay

The six source modules are in `BrauerCounterexample/`; actual Lean 4.33.1 oleans
are retained in `out/BrauerCounterexample/`. `AxiomAudit.lean` imports these six
artifacts and recursively audits the six endpoints. Its compiled artifact is
`out/AxiomAudit.olean`. Full combined compiler logs, exit codes and commands are
under `logs/` and `commands/`. Every first compiler attempt succeeded.
`docs/provenance/axiom-audit-result.json` parses the separate audit output.

`docs/provenance/lean-path.txt` contains only this port's output directory,
checker-pinned dependency cache directories, and the Lean 4.33.1 standard library.
It includes neither the native project's output nor any 4.36 artifacts.
`checker-pins.json` records every pinned dependency. `environment-check.json`
records the actual Lean version, mathlib revision, and clean tracked checkout.
`receipt.json` and `SHA256SUMS` bind the final artifacts and evidence.

From this directory run `python3 compile.py` to replay all six modules followed
by the separate audit, or pass endpoint names to replay a selected suffix.
The runner records a new full log and exit record for each actual compiler
invocation. It compiles one module at a time with `-j1`, the shared project
resource slice and shared flock. Lock acquisition is nonblocking: busy attempts
launch no compiler, sleep briefly, and yield to native workers. A short pause
between modules also gives already queued native workers priority. It never
pauses native work or queues a second compiler request.

Consumers must compile and audit their actual checker-version modules and follow
the applicable submission and proof-link process. This port grants no acceptance
or proof credit by itself.
