# Persistent pinned Lean diagnostics

This route is prepared source only. No server or compiler has been launched.
Root must release a session after native compilation/replay priority clears.
The final official CLI check still needs a fresh complete kernel replay.

`prepare.py` freezes `InitialDiagnostic.lean` at source SHA-256
`75d34f3ed203b18f446cd7e4a87e9979c4452a33518a22fd9c8a1260602bf7f6`.
Its protected prefix consists of the actual D import followed byte-for-byte by
the normalized Right+Cyclic prefix `4e48ef45…`. The boundary is LSP position
`{"line":1451,"character":0}`, computed from the actual source in UTF-16.
Thirty Through declarations have synchronous recursive Std3 traversal and
before/after markers. Their proof source chunks remain unchanged.

`session.py` launches exactly one pinned `lean --server -j1` watchdog with one
document worker under the shared compile lock and ten-GB project slice. The
complete eight-supplier checker4.33 overlay and all pins/hashes are checked at
launch. The lock stays held for the session, including idle time; shut the
session down before returning compiler priority to native work. The bounded
server lifetime begins after lock acquisition. No `-o`, Lake build, pip package,
native artifact, engine mutation or publication action is used.

The document URI is `untitled:BrauerPinned433Diagnostic.lean`. This is supported
by the pinned source, not an assumed editor convention:

- `Lean/Server/Utils.lean:197` maps non-file URIs to external module names.
- `Lean/Server/Watchdog.lean:840` passes that URI directly to a document worker;
  `:1230` accepts it in `didOpen`.
- `Lean/Server/FileWorker/SetupFile.lean:84` returns `noLakefile` immediately for
  non-file URIs, before any Lake invocation.
- `Lean/Server/FileWorker.lean:424` uses the supplied header imports in that
  branch. The inherited manual `LEAN_PATH` therefore supplies the checked ports.

`dependencyBuildMode` is also explicitly `never`. `preparation.json` records
these source locators and SHA-256 hashes. No native4.36 workspace discovery is
needed for the untitled document.

After explicit root release, run from this directory, using the actual release
text in the authorization argument:

```sh
python3 session.py --launch --authorization 'actual root release text' --session-dir sessions/run-1 --lifetime-seconds 1800
```

The process runs persistently. Its session directory contains `state.json`, raw
incoming LSP messages, outgoing message summaries, stderr phase/Std3 output,
versioned complete source snapshots, and per-command receipts. Use
`enqueue.py SESSION COMMAND_JSON_FILE` to atomically enqueue a command. Control
commands are JSON objects with one of these actions:

- `status`, `wait`, `shutdown`, or `abort`.
- `plain_goal`, with an LSP `position` object.
- `replace_unique`, with `expected_version`, `expected_source_sha256`, `old`
  and `new`. The old text must occur exactly once in the editable suffix. The
  current version/hash are in session state.

Only `replace_unique` changes source. It computes a UTF-16 range and sends
`textDocument/didChange` with that range. It rejects prefix changes, missing or
ambiguous old text, stale versions and stale source hashes. It never sends a
full-document replacement. Wait until the prefix gates have completed and the
first Through hotspot is identified before making a repair. Keeping the URI,
imports, prefix bytes and range-before-edit unchanged permits Lean to reuse its
prefix snapshots rather than spend another 334 seconds on the prefix.

`textDocument/waitForDiagnostics` barriers are versioned. Completion means that
the version's diagnostics have been produced; it is not itself a proof success.
Check error diagnostics and actual Std3 markers as well. Stderr has no LSP
version, so its observations are deliberately labelled with an observed current
version rather than claimed as version-bound proof evidence. A worker restart
or crash may invalidate reuse; the raw progress/messages preserve that evidence.

The JSON-RPC framing and UTF-16 range handling passed three Python tests,
including astral Unicode, surrogate-boundary rejection and prefix protection.
The Python files pass syntax compilation. The transport has not been exercised
against a live Lean server; that remains part of the authorized diagnostic run.

# `with_reducible` assessment

The pinned built-in tactic at
`Lean/Elab/Tactic/ElabTerm.lean:311` runs its child tactic using
`Lean.Meta.withReducible`. `Lean/Meta/Basic.lean:1281` defines that as reducible
transparency, unfolding only declarations tagged reducible. It is an ordinary
built-in tactic; it introduces no source attribute, metaprogram declaration,
axiom or alternative mathematical assumption. The official banned-pattern list
does not prohibit `with_reducible`.

The native local irreducibility attribute protects the presentation P, Right
closure R and decorated set D while allowing default transparency elsewhere.
All three root suppliers are ordinary `noncomputable def` declarations. In the
site source P is a reducible transparent alias to the public P definition;
reducible transparency can expose that alias and then stop at the public
definition. Thus `with_reducible exact (without_expected_type (...))` may avoid
unwanted P/R/D unfolding at an identified application or `Eq.trans` hotspot.

It is not a general equivalence to the old attribute: it also stops unfolding
other semireducible helpers, which the native default mode could unfold. A
necessary helper conversion may therefore fail. Explicitly unfolding only a
confirmed small helper could be needed before that exact application. The
kernel still checks the resulting term against the original statement.

No `with_reducible` change has been applied to the frozen diagnostic or policy
sources. First identify the failing/stalled declaration, then test a narrow
range edit in the persistent session and retain its source/version evidence.
