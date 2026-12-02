# RightTokenClosure: verified source check without export

The complete original API-compatible RightTokenClosure source passed Lean 4.33.1
with mathlib 0df444a360eaa60ab8c11dca51a86af692955474, default asynchronous
scheduling and no profiler directives. The actual call omitted `-o`, checked all
source declarations, and printed recursive axioms for `RightTokenClosure`:

```
[propext, Classical.choice, Quot.sound]
```

Actual compiler exit: **0**. Whole-call wall time: **71.186 seconds**.
This is source/kernel/recursive endpoint-AX evidence, not an exported artifact
or a separate imported-artifact audit. No RightTokenClosure.olean is available
from this port, and no native or official checker credit is claimed.

The checked file is `development/RightTokenClosureNoExport.lean`. Its prefix is
byte-for-byte the complete `BrauerCounterexample/RightTokenClosure.lean` port;
the only appended command is `#print axioms RightTokenClosure` (plus a comment).
The original API port differs from the native source only by renaming the
private conditional lemma `ite_eq_right` to the older `if_neg`. The public
accepted type/value and English cup-mate, source-certificate and dot-power
proof methods are preserved. The sourceRelations theorem and its private
helpers are recursive proof dependencies of RightTokenClosure; their names
were not separately printed in this successful call.

The actual source, command, full compiler output and exit/time record are bound
by `right-token-closure-source-check-receipt.json` and
`RIGHT_TOKEN_CLOSURE_SOURCE_CHECK_SHA256SUMS`. The call is recorded in
`commands/RightTokenClosureNoExport.json` and
`logs/RightTokenClosureNoExport-attempt-1.{json,log}`. It used the existing checker
supplier artifacts and pinned output-only search path from
`docs/provenance/lean-path.txt`, the shared project slice/flock, `-j1`, and an
explicit 180-second timeout. Reuse requires the same pinned environment and
actual consuming-source check; no 4.36 artifact was imported into 4.33.

The historical export attempts remain untouched: the first `-o` call timed out
at 900 seconds with exit143 and no diagnostic; the development phase/profiler
`-o` call timed out at 120 seconds with exit124. In that diagnostic, all synchronous
declarations completed 60.310 seconds after the first marker; the command then
remained in post-declaration finalization until the limit. These observations
isolate an export-request-dependent failure in these checks, without proving
which persistent extension or serialization routine is responsible.

`right-token-closure-receipt.json` and `RIGHT_TOKEN_CLOSURE_PORT.md` preserve the
initial pending/export history; this additive source-check receipt records the
successful no-export route. Do not repeat the unchanged export driver as if it
were verified. The native 4.36 source, credits and receipts, and all successful
six-module/presentation-port evidence remain unchanged.

Local notation normalization for the site syntax policy is a separate owned
transformation. This successful original-source check does not grant its
normalized output proof credit; that exact output still needs its own complete
source check and recursive AX audit. The final disproof also remains outside
this component's scope.
