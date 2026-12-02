# Actual development status

Current checkpoint after restart: the corrected tool compile and corrected
source generation both passed (see `corrected-tool-queued-receipt.json` and
`sourcegen-queued-receipt.json`). The current normalized Right source is
SHA-256 `bd6f927a2c1b9b2b5302fa9ecae70149a73cb8c3d1fbcdedfe08ccc6297b088f`.
Its replayed edit scan passed, including 94 identity, 61 tensor and 25 stack
expansions, with all 61 required `without_expected_type` wrappers retained.
The guarded Right+Cyclic source check is owned by the checker-cyclic worker;
its running/check receipts, rather than the historical attempts below, decide
whether that proof source has passed. This file does not claim its result.

The current verified native Through source has a separate ordinary-application
and policy-clean draft under
`integration-preparation/current-closure/unverified-through/`. Its eight
semantic metaprogram blocks have ordinary term replacements. The policy draft
removes development options and irreducibility attributes, with its exact
statement retained and static scan passed. Complete checker-version elaboration
and recursive standard-three axiom validation remain pending. The directory
name preserves its earlier history; it does not override current native credit.

The following paragraphs preserve the earlier diagnostic history.

The immutable input port is bound in `input-binding.json`: source SHA-256
`9afa27e3bf479e6b2b02c3fe62a478d995ebd356269c64b35f5626ba3fe9d936`.
Its original 4.33 exported-artifact check timed out at900 seconds without an
artifact; this subtree does not relabel it successful.

Actual short tool checks found these development-only issues, repaired in the
current source:

- Putting an empty `out/BrauerCounterexample/` package prefix first in `LEAN_PATH`
  shadows the verified presentation artifact. Tool/source checks now use the
  verified upstream path directly. Artifact-import checks alone put normalized
  outputs first, with hashed supplier-only links for Frobenius data/presentation.
- Multiline record expressions and the reserved local identifier `notation`
  required parser corrections.
- `liftMacroM` needed an explicit `CommandElabM` result annotation inside the
  statistics transformer. This is a tool type-inference issue, not proof scope.

The corrected tool has subsequently yielded exit75 before Lean starts whenever
a native compiler owns the nonblocking shared slot. No normalized source has yet
been emitted, and no normalized proof/audit/connection check has succeeded.
`logs/` binds every actual attempt; `receipt.json` remains explicitly pending.

The original phase diagnostic localizes its elapsed time after synchronous final
declaration markers; the official checker uses no `-o`. Therefore a separate
bounded no-export replay/audit route is prepared, without claiming it has run.
Tool API work and all proof methods remain intact. No native files/state or
upstream caches were changed.

The next natural slot produced a successful tool compile and actual macro-based
source generation:94 identity,61 tensor and25 stack expansions. Public endpoint
text stayed identical, and the official banned-pattern support scan passed.
Inspection then found Lean's syntax sanitizer rendered captured projection
identifiers with inaccessible daggers (`op.stack✝`, etc.). No proof replay was
attempted on that candidate. Its exact source/edit/scan records are retained in
`history/attempt-1/`.

The current tool source narrowly reifies only macro-scoped generated identifiers
whose scope-erased names are `op.identity`, `op.tensor`, `op.stack`, rebuilding
those three source identifiers before syntax formatting. Operands, grouping and
`without_expected_type` remain unchanged. It rejects residual dagger identifiers.
This corrected source awaits its own tool rebuild/normalization check; the prior
successful tool artifact does not certify the changed tool source.
