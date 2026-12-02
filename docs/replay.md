# Standalone native replay

The native project uses Lean **4.36.0-rc2**, mathlib
`65d730f7150f21fdfa32f3e73a3f549c1f96a0e9`, and the exact 64-module owner
closure at `e365e037251b6961dd46aad7dd37066d28745dcf` in
`vendor/mackey-core`. These are the native pins, separate from the checker
compatibility work under `submission/checker/`.

In the original native workspace, inspect readiness with this read-only command:

```sh
python3 scripts/replay.py preflight
```

The commands require POSIX Python 3.9 or newer, elan/Lake for compilation, and
user systemd only when the optional `--slice` flag is supplied.

It exits nonzero unless **every current plan endpoint** has matching native
source, `state.proved`, compiled artifact and successful compile/recursive
standard-three axiom evidence. It also checks accepted translation bindings,
project/owner pins and the exact owner seed closure. The native proof graph
must be verified, cover the current plan, bind each current proof hash and
direct dependencies, have no repairs/holds/blocker, and have a current input
hash. The graph hash follows the native `proofGraphInput` JSON protocol; the
script imports no engine code. Alternate native proof workspaces are rejected
rather than silently accepted. A passing count alone never grants readiness.

While native work is incomplete, stop here. The script does not generate an
aggregate, compile, reserve the compiler slot, or claim final verification.
`--json` gives the exact pending IDs and individual diagnostics.

The following archive-producing sequence is for that native workspace, which
already has the receipt-matching native artifacts. A source-only Git clone
cannot pass `preflight` or `prepare`: `.lake` artifacts are untracked. Use the
restoration path below for a new clone; do not bypass these gates.

After the native workflow has completed **all** endpoints and its final graph
verification, install the `lean-toolchain` with elan and restore dependencies
from the checked-in `lake-manifest.json`. Do not run `lake update`. Then:

```sh
lake exe cache get
python3 scripts/prepare-owner.py
python3 scripts/replay.py preflight
python3 scripts/replay.py prepare --run evidence/replay/final-01
python3 scripts/replay.py build --run evidence/replay/final-01
python3 scripts/replay.py audit --axioms-only --run evidence/replay/final-01
python3 scripts/replay.py status --run evidence/replay/final-01
```

`prepare-owner.py` verifies the exact pinned owner sources and reuses matching
artifacts, compiling only missing or changed members of the recorded 64-module
closure. It audits the owner declarations actually reused. It does not build
the upstream owner repository. The replay build follows the project's actual imports and that vendored closure.
It does not rebuild the upstream owner repository or Mathlib. If a pinned
external default facet is stale or missing, it stops with a cache-restoration
diagnostic before any local build.

`prepare` is gated by complete native readiness. Only then does it create the
aggregate imports and a new frozen replay directory. It refuses to overwrite
an existing run or unrelated aggregate content. `build` computes an import-topological order of the exact 64 owner modules,
all current native modules, and the aggregate. It first checks every direct
external non-core import using `lake --no-build build +Module` (default
facets), then awaits a separate `lake build +Module` for each local module.
The default module facet includes the IR artifacts needed by later local jobs;
using only `:olean` could leave later jobs to build missing imports in parallel.
Finally, `lake --no-build build BrauerCounterexample` requires the whole library
to be up to date. Each actual command, exit code, full per-command log and log
hash is recorded in `build.json`; `build.log` summarizes that sequence, and the
receipt binds the resulting actual kernel-importable OLean artifacts. `audit --axioms-only` independently imports the built aggregate and
checks that all five generated definition declarations contain the exact
reviewed types and bodies, ignoring layout whitespace only. The actual library
build kernel-checks those bodies in their module contexts. It then recursively prints
axioms for every endpoint and the used owner declarations, and permits only
`propext`, `Classical.choice`, and `Quot.sound`. Use a new run name after a
failure or changed input; retain the previous evidence.

Optional duplicate function-equality examples for definition bodies are available
with `audit --definition-value-guards`. They are separate diagnostics: an earlier
checker run spent its 600-second budget re-elaborating such an example after the
actual closure implementation and axiom audit had passed. The recorded final audit
uses the native coordinator’s completed endpoint/link verification, exact reviewed-source binding, and the fresh recursive axiom audit instead of
putting those duplicate examples on the publication path. The final receipt
records which checks actually ran; it never claims optional equalities passed.

Native historical compile receipts are copied into the run and left unchanged.
Lake's outputs can differ from direct native compilation. The new `build.json`
and `final.json` bind those actual outputs, source hashes, pins, graph inputs,
and the separate current audit. `status --run ...` checks this fresh receipt
chain rather than pretending the historical artifact hashes still match.

Build and audit use a portable project-derived `flock` and
`LEAN_NUM_THREADS=1`; they never invoke the workflow engine. The environment
setting alone does not establish an external-process concurrency cap: Lean
can grow its worker pool while tasks wait. Sequential, separately awaited
module commands provide the local heavy-process serialization; pinned external
dependencies must already pass the nonbuilding preflight. The source-only
scheduling evidence is in `docs/research/lake-build-serialization.md`. On the original workstation, add
`--slice leanworkflow-f8952ffa841e1be6.slice` to both commands to retain its
existing systemd memory bound. Other machines can use their own existing user
slice or omit the option. These commands actually compile; run them only after
the native completion gate and when the shared resources are available.

After a successful current `status`, an optional archive command is available:

```sh
python3 scripts/replay.py archive --run evidence/replay/final-01 \
  --output evidence/replay-archives/final-01.tar.gz
```

The archive contains an explicit allowlist of project and vendored-closure
oleans, available sidecars, corresponding sources, pins and replay evidence.
It excludes Mathlib/dependency caches, `state.json`, `translations/`, credentials,
and unrelated files. **The full matching repository plus the artifact archive
is the deliverable.** The archive is not a standalone source repository.
`ARTIFACT_MANIFEST.json` binds every packaged project file;
`RESTORE.md` describes toolchain/cache restoration and overlay into a matching
source checkout. The archive has a separate SHA256 receipt.

For a fresh machine, first obtain a full clean checkout of the matching release
commit, including its verified `state.json`, translations, native compile
receipts and external-verification records. Obtain the final archive and its
published SHA256 receipt from that release. No such final archive is asserted
to exist while native work is incomplete. Verify the archive's SHA256 against
the published receipt, inspect its relative paths with `tar -tzf`, and overlay
it into the checkout with `tar -xzf`. From the checkout root, verify all packaged
file hashes before running any restoration/build command:

```sh
python3 - <<'PY'
import hashlib, json
from pathlib import Path
for name, expected in json.loads(Path('ARTIFACT_MANIFEST.json').read_text())['files_sha256'].items():
    assert hashlib.sha256(Path(name).read_bytes()).hexdigest() == expected, name
print('Packaged file hashes match')
PY
```

Install the recorded elan toolchain, restore the dependencies pinned by
`lake-manifest.json` without `lake update`, and run `lake exe cache get` for
Mathlib. Then use the archived run name, for example:

```sh
python3 scripts/replay.py status --run evidence/replay/final-01
```

This read-only gate checks the original native sources, receipts, graph and
current bindings together with the archived post-Lake artifact/build/audit
chain. It does not weaken strict native `preflight`: if Lake changed artifact
bytes, `preflight` intentionally still rejects them against the historical
native hashes. Do not run `prepare` on the bare clone or relabel the fresh
outputs as historical native artifacts. Archive restoration and `status` are
the receipt-authorized path for this matching checkout.

An independent rebuild should likewise preflight external default facets,
then build one actual-import-topologically ordered local module per awaited
`lake build +Module` command and finish with
`lake --no-build build BrauerCounterexample`, followed by
`lake env lean -j1 evidence/replay/final-01/AX.lean` in a separate restored copy.
A single unconstrained library build is not the memory-bounded replay path.
Retain its new output independently: any changed artifact bytes invalidate the
archived final receipt for that copy. The current tooling does not issue a new
replay run from a restored post-Lake snapshot; its `prepare` path remains gated
by the original native artifacts. Neither restoration nor these receipts grant
native proof credit, official checker acceptance, or publication status.

Tooling validation covers Python syntax and the real incomplete preflight only;
the serialized ready-build path is not yet exercised. The gated ready/build/audit/archive paths require their first
actual execution after native completion; they have not been claimed tested.

The final-01 run actually completed all 82 build/up-to-date steps and the fresh
recursive axiom audit for all 15 endpoints plus five reused owner declarations.
Extra copied-type examples were interrupted at the owner’s request to wrap up;
their source and incomplete log are preserved in optional-type-guard-attempt-1.
No pass is claimed for that additional diagnostic. Omit --axioms-only only when
intentionally running those extra examples.
