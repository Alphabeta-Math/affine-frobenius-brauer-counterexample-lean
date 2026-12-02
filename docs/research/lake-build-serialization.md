# Native replay scheduling: source-only recommendation

Scope: pinned Lean/Lake `v4.36.0-rc2`, current `scripts/replay.py`; no compiler, build, scheduling benchmark, replay edit, native-state change or proof credit. Exact read sources and SHA256 values are archived in `lake-serialization-source/provenance.json`.

`LEAN_NUM_THREADS=1` is a runtime thread-pool setting, not a documented semaphore for external Lean processes. `runtime/object.cpp:1106–1121` reads it when initializing the task manager. `Init/Core.lean:626–639` and `runtime/object.cpp:1019–1043` explicitly allow the pool to grow during a task wait, and can temporarily run more tasks than the configured size. This means the environment setting alone does not establish the hard process-serialization guarantee required by a 6 GiB resource budget. I have not experimentally demonstrated concurrent compiler children in this project; the conclusion is absence of a sufficiently strong scheduling guarantee, not an observed OOM or scheduling failure.

The relevant Lake chain is concrete: `Lake/Build/Library.lean:66–75` combines the library module `elabArts` jobs with `job.mix`; `Lake/Build/Job/Monad.lean:169–173,222–254` schedules asynchronous jobs/continuations; `Lake/Build/Module.lean:1104–1117,1137–1152` calls `buildLean` from elaboration jobs; `Lake/Build/Actions.lean:42–82` invokes the external Lean command; `Lake/Util/Proc.lean:29–45` uses `IO.Process.output`. The latter (`Init/System/IO.lean:1544–1557`) spawns a child and captures its output, with a dedicated stdout-reader task; it contains no global child-process semaphore. The standard output-reading and `waitpid` calls are genuinely blocking (`runtime/io.cpp:593–610`, `runtime/process.cpp:354–365`). Lake help lists `--no-build` and `--fail-fast`, but no `-j`/max-jobs external scheduler control (`Lake/CLI/Help.lean:56–64`). No claim is made that a single ordinary blocked process read itself expands the pool; the documented expansion occurs on task waits.

## Minimal proposed replay adjustment (not implemented)

Keep the existing frozen source/receipt bindings, shared outer lock, systemd resource slice and `LEAN_NUM_THREADS=1`. Derive a checked topological order from actual import edges of the exact 64 owner modules, the 15 native modules and the aggregate module. Restrict the local graph to that frozen 80-module set; verify every local import is in the set and all external dependencies already have the intended pinned artifacts. Do not use plan order or the owner's manifest order without checking import edges.

For each module in that order, invoke **one process and await its successful exit**:

```text
lake build +Module.Name:olean
```

Do not pass all 80 targets to one command. Earlier local dependencies must remain up to date, so each invocation can build at most the current local module. Reject/log any unexpected upstream rebuild instead of allowing a global dependency build. The final aggregate belongs last. This obtains actual kernel-importable `.olean` artifacts; it does not substitute a C executable or a no-export source check for the replay's artifact requirement. The pinned implementation of `:olean` fetches `elabArts` and returns the actual OLean path (`Lake/Build/Module.lean:1250–1269`); it may emit accompanying elaboration/compiler artifacts as part of the configured module build, but no executable target is requested.

After the sequential passes, perform a nonbuilding library consistency check:

```text
lake --no-build build BrauerCounterexample:elabArts
```

`--no-build` must fail rather than silently rebuild stale targets. It can still schedule inexpensive checks but cannot begin a missing heavy compilation. Keep the existing separate imported-artifact recursive axiom audit and exact source/olean hashes. On any stale/missing dependency, preserve its diagnostic and repair the bounded supplier connection rather than silently broadening the build.

This is a recommendation for root to review, not an edit to `scripts/replay.py`. It preserves its intended proof scope while replacing an insufficiently explicit resource-scheduling assumption with process sequencing.
