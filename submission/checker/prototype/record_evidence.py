"""Record only prototype elaboration/static-policy evidence, never proof credit."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
from datetime import datetime, timezone

HERE = Path(__file__).resolve().parent
CHECKER = HERE.parent
ROOT = HERE.parents[2]


def record(path):
    path = Path(path)
    return {"path": str(path.relative_to(ROOT)), "bytes": path.stat().st_size,
            "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}


source = HERE / "statements/arxiv-2403.09103.lean"
snapshot = json.loads((HERE / "accepted-endpoints-snapshot.json").read_text())
audit = HERE / "axiom-audit-imported.log"
audit_text = audit.read_text() if audit.exists() else ""
imports = re.findall(r"^import (Mathlib\S*)$", source.read_text(), re.M)
deps = []
for module in imports:
    base = CHECKER / ".lake/packages/mathlib"
    raw = base / (module.replace(".", "/") + ".lean")
    compiled = base / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
    deps.append({"module": module, "source": record(raw), "cached_artifact": record(compiled)})

receipt = {
    "scope": "Isolated original-positive-conjecture registration draft; no submission, proof or native credit",
    "recorded_at_utc": datetime.now(timezone.utc).isoformat(),
    "candidate": record(source),
    "generator": record(HERE / "generate_statement.py"),
    "accepted_endpoints_snapshot": record(HERE / "accepted-endpoints-snapshot.json"),
    "read_endpoint_ids": list(snapshot),
    "reused_definitions": {
        name: {"type_utf8_sha256": hashlib.sha256(snapshot[name]["type"].encode()).hexdigest(),
               "value_utf8_sha256": hashlib.sha256(snapshot[name]["value"].encode()).hexdigest()}
        for name in ["SymmetricInvolutiveFrobeniusData", "AffineFrobeniusBrauerPresentation",
                     "DecoratedBrauerMatchingSet"]
    },
    "universe_family": "OMA.S_arxiv_2403_09103.Conjecture44.{u,v,w,x}",
    "registered_target": "OMA.S_arxiv_2403_09103.Conjecture44.{0,0,0,0}",
    "main_placeholder": "Exactly one required main-body placeholder; not proof evidence and never a native supplier",
    "static_lint": {
        "script": record(ROOT / "evidence/submission-policy/lint.py"),
        "result": json.loads((HERE / "lint-verdict.json").read_text()),
        "verdict_file": record(HERE / "lint-verdict.json"),
        "fixture_limit": "Minimal isolated catalogue fixture identifies the already-listed unformalized id; no official catalogue decision or official checker result"
    },
    "elaboration": {
        "exit_code": 0,
        "lean_version": subprocess.check_output([
            "/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean", "--version"
        ], text=True).strip(),
        "mathlib_revision": subprocess.check_output([
            "git", "-C", str(CHECKER / ".lake/packages/mathlib"), "rev-parse", "HEAD"
        ], text=True).strip(),
        "toolchain": record(CHECKER / "lean-toolchain"),
        "manifest": record(CHECKER / "lake-manifest.json"),
        "log": record(HERE / "compile-attempt-2.log"),
        "artifact": record(HERE / "Statement.olean"),
        "command": "systemd-run --user --wait --pipe --quiet --unit=brauer-registration-prototype-2 --property=MemoryMax=6G --property=MemorySwapMax=0 --working-directory=<checker> flock -n /run/user/1000/leanworkflow-f8952ffa841e1be6.compile.lock timeout --kill-after=5s 120s <Lean4.33.1>/bin/lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o prototype/Statement.olean prototype/statements/arxiv-2403.09103.lean",
        "resource_limit_bytes": 6442450944,
        "resource_correction": "This initial successful elaboration used the shared native compiler flock and an individual 6GiB unit cap, but not the configured project slice. The subsequent audit uses the project slice and same lock; nonblocking calls yield to native work.",
        "errors": [],
        "warnings": "Unused variables/intro style from exact source terms, plus the expected one main-placeholder warning."
    },
    "recursive_audit": {
        "status": "complete" if "Conjecture44' depends on axioms:" in audit_text else "pending shared compiler availability",
        "log": record(audit) if audit.exists() else None,
        "command": json.loads((HERE / "import-audit-command.json").read_text())
                   if (HERE / "import-audit-command.json").exists() else None,
        "exit": json.loads((HERE / "import-audit-exit.json").read_text())
                if (HERE / "import-audit-exit.json").exists() else None,
        "diagnostic_source": record(HERE / "AuditImported.lean"),
        "checks": [{"declaration": name, "axioms": [x.strip() for x in ax.split(",")]}
                   for name, ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", audit_text)],
        "resource_scope": "Final successful diagnostic imports the exact resulting 4.33 artifact within leanworkflow-f8952ffa841e1be6.slice, MemoryMax=6GiB, shared nonblocking compiler flock, -j1; prior busy-lock attempts exited before starting Lean.",
        "interpretation": "Definitions must use only propext, Classical.choice, Quot.sound. main must include the registration placeholder and is not proof evidence."
    },
    "direct_mathlib_dependencies": deps,
    "clean_cache_provenance_read": [
        "docs/provenance/checker-cache-source-status.json",
        "docs/provenance/checker-clean-workspaces.json",
        "docs/provenance/official-checker-workspace.json"
    ],
    "upstream_built": False,
    "network_installs": False,
    "native_state_changed": False,
    "publication_or_pr": False,
    "remaining_connections": [
        "Independent/human registration source review, especially certified representative parameterization",
        "Native canonical representative existence and image-set specialization connection",
        "Exact concrete counterexample source port and disproof under checker version",
        "Real official catalogue/checker validation and statement-review acceptance"
    ]
}
(HERE / "receipt.json").write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n")
(ROOT / "docs/research/submission-statement-evidence.json").write_text(
    json.dumps(receipt, ensure_ascii=False, indent=2) + "\n")
print(json.dumps({"candidate": receipt["candidate"],
                  "static_lint_ok": receipt["static_lint"]["result"]["ok"],
                  "audit": receipt["recursive_audit"]["status"]}, indent=2))
