# Source-only portability audit

Audit baseline: checkpoint `e659de4`. This audit read tracked paths, link targets,
artifact bytes, and the replay sources. It created only this report, the link
inventory, and a nonapplied proposed patch under this directory. No Lean,
replay, compiler queue, proof, artifact, state, active port output, Git index,
branch, or publication mutation occurred.

## Necessary link conversion

Exactly four Git-tracked symlinks have absolute workstation paths. All four point
to two existing, Git-tracked regular files **inside the same project**; there are
no externally supplied tracked symlink targets. A clone at another directory
will retain the old absolute paths rather than point to its own artifacts.

| Link directory | Names | Required relative targets |
| --- | --- | --- |
| `submission/checker/decorated-set-port/out/BrauerCounterexample/` | `AffineFrobeniusBrauerPresentation.olean`, `SymmetricInvolutiveFrobeniusData.olean` | `../../../algebra-port/out/BrauerCounterexample/` followed by the same filename |
| `submission/checker/syntax-normalization/out/BrauerCounterexample/` | same two filenames | same relative targets |

`tracked-symlinks.json` records every old target, proposed target, Git blob,
resolved project path and actual artifact SHA256. Each proposed relative target
was resolved without changing the filesystem and reached exactly the same
regular file. The two artifact SHA256 values are:

- Presentation: `88883db63d24c436e3d806d0965ba1df5ecd62eecf9aff0c14b09d5f3bff157c`.
- Frobenius data: `84a467384e54a20a69511eb9d20e4c3268e12c50c665d65988729dc3b9166338`.

`proposed-relative-symlinks.patch` is the exact proposed four-link conversion,
not an applied change. It changes the symlink text only. It neither copies nor
recompiles the targets, so the target bytes and artifact receipt hashes remain
unchanged. Recheck the inventory against the then-current links before applying.

No checked-in Python or shell script creates these links (`symlink_to`,
`os.symlink`, or shell symbolic-link creation). The checker port runners consume
existing `out/` paths. Thus a fresh clone does not repair the absolute links by
running those scripts; the relative conversion itself is required.

## Cache paths and scope of checker runners

The standalone native replay uses project-derived paths: `scripts/replay.py`
lines 20–21 select the checkout root and `.lake/build/lib/lean`, and
`scripts/prepare-owner.py` creates missing owner output parents at lines 49–50.
The documented `lake exe cache get` restores the pinned dependency caches;
neither mechanism requires the original checkout location. Native replay does
not consume the four checker links.

The checker development runners are explicitly workstation-bound historical
execution tools, not a portable restoration entrypoint. For example,
`submission/checker/decorated-set-port/run-check.py` lines 33–38 loads recorded
commands and absolute `LEAN_PATH`/`LEAN_SYSROOT`, and
`submission/checker/syntax-normalization/run.py` lines 13 and 43–49 selects the
original elan installation, systemd slice/lock and recorded upstream paths.
Their provenance files retain those historical paths. Converting symlinks does
not make these runners relocatable. If the release promises rerunning these
development commands, it must additionally derive the toolchain and dependency
paths from the new checkout/elan installation; rewriting historical receipts is
not appropriate. The native replay promise requires no such checker-runner edit.
The final canonical submission is separately staged by the real official
checker; no `Statement.olean` renaming is a relocation repair.

## Native final-ready/build/audit/archive source gate review

No additional concrete native replay packaging blocker was found by source
inspection. These observations are not execution credit:

- `prepare` invokes the complete native readiness gate before creating the
  aggregate or replay directory (`scripts/replay.py` lines 422–441). Readiness
  checks every current endpoint source/proved/receipt/accepted translation,
  successful compile and recursive standard-three evidence, artifact hashes,
  and the current verified graph (`inspect_native`, lines 160–234).
- `build`, `audit`, `status` and `archive` reload the frozen current native
  bindings. Build serializes actual import-topological local default facets
  and preflights external cache facets without rebuilding them. Audit checks
  exact accepted types/definition values and actual imported axioms. The code
  preserves current output hashes separately from historical native hashes.
- The archive is deliberately an overlay on a matching full source checkout.
  The source allowlist includes built local/owner artifacts, available sidecars,
  corresponding sources, configs, build/audit evidence and frozen compile
  receipts (`scripts/replay.py` lines 531–538). Archive member names are
  project-relative, escape checks run, and packaging dereferences artifact
  links (`lines 557–562`). Native `status` hashes the archived current outputs;
  it does not demand historical OLean byte equality from those outputs.
- `state.json`, all 15 accepted translation files, the external-verification
  manifest and the current 14 completed native compile receipts are already
  tracked in the baseline checkout. The full release must also include the
  actual final endpoint receipt/source and final verified graph when produced.
  The code/docs consistently require that matching final checkout alongside
  the overlay (`docs/replay.md` lines 102–144). Their omission from the artifact
  archive is therefore not a missing standalone-source dependency.

At audit time native progress remained 14/15 with an unverified graph. No frozen
ready/build/audit/archive path was invoked. Their first actual release replay
remains gated on full native completion and graph verification, as requested;
the source review does not justify bypassing that gate.
