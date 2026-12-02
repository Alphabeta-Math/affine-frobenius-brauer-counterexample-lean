# Right-token closure compatibility support

This additive port uses the actual native-credited
`BrauerCounterexample/RightTokenClosure.lean`, bound to `state.proved`, its
successful compile/axiom receipt, and its native compiled artifact. It includes
the complete source and all private support, not a proposition surrogate.
The prior six-module and presentation receipts and hash manifests are preserved.
No native sources, translations, state, or generated modules are edited.

The port uses Lean 4.33.1/mathlib
`0df444a360eaa60ab8c11dca51a86af692955474` and the existing checker Frobenius-data
and presentation artifacts. The output-only search path contains this port's
outputs, the pinned checker dependency caches, and the 4.33.1 standard library;
no native 4.36 artifacts are imported. There is no upstream rebuild or additional
proof library.

## Preserved proof

The actual purely even source equations supply the token algebra, cap slide,
even structural operations and superinterchange. The private symbolic proofs
write the two inverse bends using the source's two snake relations. Bending
the cap equation at the involuted label and using involutivity proves the cup
mate equation internally in the presented category. The actual quotient
certificates and indexed relation families then instantiate those proofs.
The dot power starts with the identity at zero and adds a dot at each successor;
the actual right-leg closure and its evenness are proved for every dot count.
No representation/evaluation hypothesis or new relation replaces this method.

The sole compatibility edit is `ite_eq_right` to `if_neg` in a private proof of
evenness of tokens. This reuses the actual missing-name diagnostics and checked
4.33.1 API repair from `docs/research/prototypes/checker433-s3/`. The full diff is
`docs/provenance/right-token-closure/source.diff`. Both public declarations,
including the endpoint's accepted type and value, remain unchanged.

## Evidence and replay

`docs/provenance/right-token-closure/native-snapshot/` retains the original
source, full successful native compile receipt, build output, audit script and
recursive axiom output. Adjacent JSON records bind their hashes, the actual
native source/artifact/credit, the accepted endpoint and checker suppliers.

`RightTokenClosureAxiomAudit.lean` separately imports the port artifact and
recursively audits every explicit public declaration:
`RightTokenClosure_sourceRelations` and `RightTokenClosure`. Their recursive
checks include the private proof dependencies. Only `propext`,
`Classical.choice`, and `Quot.sound` are permitted. Full combined compiler
outputs and actual exit records are under `logs/`, and commands under
`commands/`. The original first source command is retained separately; its
15-minute total wall deadline is enforced by the recorded PID watchdog. Future
source commands use explicit `timeout` (15 minutes); the import audit uses an
explicit two-minute bound. The final compatibility result, including any honest pending or
failure status, is `right-token-closure-receipt.json`; source preparation alone
is not evidence of a successful compile or audit.

From this directory, `python3 compile-right-token-closure.py` attempts the
source build and then the separate audit. It uses one compiler at a time,
`-j1`, the shared 6GiB resource slice and a nonblocking shared flock. Its default
is one slot attempt per target: a busy slot launches no compiler and reports
pending rather than queuing. After a successful source build, only a pending
audit can be retried with:

```sh
python3 compile-right-token-closure.py RightTokenClosureAxiomAudit
```

No native proof credit, official checker acceptance, or completed final disproof
is claimed by this compatibility support.
