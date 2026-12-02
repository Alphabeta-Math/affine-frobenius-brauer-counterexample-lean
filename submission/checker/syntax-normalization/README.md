# Right closure syntax compatibility

Development-only work. This subtree does not change native proof sources, grant
proof credit, register a statement, or produce `OMA.disproof`.

`tool/Normalize.lean` parses the immutable original 4.33 Right port using Lean's
command parser. It elaborates only the source's namespace/section/open, initial
variable and three local notation setup commands; it never re-elaborates the
original proof declarations. It recursively invokes the actual registered
macros for the owned `I`, `⊗ₛ` and `≫ₛ` syntax nodes. Expanded terms are printed
by Lean's syntax parenthesizer/formatter, wrapped in parentheses and spliced at
their parsed source spans. All other proof text and comments are preserved.
Before printing, only the macro-scoped generated projection identifiers whose
scope-erased names are `op.identity`, `op.tensor`, `op.stack` are rebuilt as those
source identifiers. They refer to the source's unchanged section variable `op`;
there is no shadowing `op` binder within the notation scope. Operand identifiers
are left intact. Residual inaccessible dagger names cause generation to fail.
The original three notation declarations and `quotPrecheck` wrapper are removed.
The original global numeric heartbeat option becomes an allowed local wrapper
on each declaration. Existing local numeric wrappers remain valid.

This is narrower than reformatting every command and avoids manual precedence
editing. In particular `without_expected_type` and the actual parsed tensor/
stack associativity remain in the emitted support. Only tooling/audit files
import Lean or execute development diagnostics; the normalized proof does not.

From this directory, the bounded nonblocking commands are:

```sh
python3 run.py tool
python3 run.py normalize
python3 check_source.py
python3 run.py compile
python3 run.py audit
python3 run.py audit-original
```

They use Lean 4.33.1, checker Mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
the existing clean cache, the shared project 6GiB resource slice, `-j1`, and the
nonblocking native compiler lock. A busy lock exits 75 without starting Lean.
Tool/import diagnostics have a 120s bound; the complete proof replay has a 15m
bound. Give native workers priority before retrying any busy command.

The separate imported-artifact recursive audit enumerates every normalized
module constant, including private and generated support, and permits only
`propext`, `Classical.choice`, `Quot.sound`. It also records both public endpoint
types/values so original and normalized elaborations can be compared. Static
scanning reuses the exact snapshotted official comment stripper and banned
patterns. This support-only scan does not claim full official submission lint.

Current status is recorded in receipts/logs when execution occurs. Source/tool
preparation alone is not a compatibility result. No successful Lean run or
axiom-audit result is claimed until its actual exit and outputs are recorded.

The official checker checks its concatenated source without `-o`. The original
Right diagnostic localized its stall after the final declaration marker; an
exported 4.33 Right artifact is therefore an optional packaging route, not a
condition on source-level kernel evidence. These separate bounded commands
provide the no-export route when measured diagnostics support it:

```sh
python3 prepare_diagnostics.py
python3 run.py check-no-export
python3 run.py audit-no-export
python3 run.py connection-no-export
```

Each is a separate no-export Lean invocation with a 180s bound. The audit input
contains the exact normalized body plus an imported development-only audit
command. That command enumerates all current-module constants, including private
and generated support, recursively checks standard3 dependencies and records the
two public type/value expressions. Its IO implementation belongs to a separate
imported tooling module and is never submitted. The connection input appends
the exact accepted type/value examples to the same normalized body. Neither
input creates `OMA.disproof`. The result receipt distinguishes these checks from
an exported-artifact import audit.

For the minimal separate-check/audit route, `ClosedAudit.lean` also includes the
exact accepted endpoint type/value connection examples before its audit command.
Thus the full-source check plus this separate connected audit suffices; the
standalone `connection-no-export` invocation is optional and need not repeat an
already completed connection. No third full replay is required without a new
failure or concern.
