"""Record only prototype elaboration/static-policy evidence, never proof credit."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
from datetime import datetime, timezone

HERE = Path(__file__).resolve().parent
CHECKER = HERE.parents[1]
ROOT = HERE.parents[3]


def record(path):
    path = Path(path)
    return {"path": str(path.relative_to(ROOT)), "bytes": path.stat().st_size,
            "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}


source = HERE / "statements/arxiv-2403.09103.lean"
snapshot = json.loads((HERE / "accepted-endpoints-snapshot.json").read_text())
audit = HERE / "axiom-audit-imported.log"
audit_text = audit.read_text() if audit.exists() else ""
audit_exit = json.loads((HERE / "import-audit-exit.json").read_text()) if (HERE / "import-audit-exit.json").exists() else {}
imports = re.findall(r"^import (Mathlib\S*)$", source.read_text(), re.M)
deps = []
for module in imports:
    base = CHECKER / ".lake/packages/mathlib"
    raw = base / (module.replace(".", "/") + ".lean")
    compiled = base / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
    deps.append({"module": module, "source": record(raw), "cached_artifact": record(compiled)})

attempts = [json.loads(f.read_text()) for f in sorted(HERE.glob("compile-attempt-*.json"))]
successful = [a for a in attempts if a["exit_code"] == 0]
assert successful and (HERE / "Statement.olean").exists(), "No successful full-scope elaboration yet"
compiled = successful[-1]
unit = next(arg.split("=", 1)[1] for arg in compiled["command"] if arg.startswith("--unit="))
compiled_log = HERE / ("compile-attempt-" + unit.rsplit("-", 1)[1] + ".log")
# Historical proof-independent artifacts are immutable evidence.
assert hashlib.sha256((HERE.parent / "statements/arxiv-2403.09103.lean").read_bytes()).hexdigest() == "955bfcafd952e2e750e9f1892fbd4f379a951cc9fa00bbb393f37c36f536a9fa"
assert hashlib.sha256((HERE.parent / "receipt.json").read_bytes()).hexdigest() == "449c5dccd9cb2fc2af18133c11bbb1984301bd1a6ef71cbe4bc0c14bf87a476b"
receipt = {
    "scope": "Full-scope update from accepted normal-word/conditional-cut D; no submission, proof or native credit",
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
        "log": record(compiled_log),
        "artifact": record(HERE / "Statement.olean"),
        "command": compiled["command"],
        "attempts": attempts,
        "resource_limit_bytes": 6442450944,
        "resource_scope": "Successful elaboration uses the exact shared project slice, 6GiB cap, nonblocking native compiler flock and -j1; busy calls yield before Lean starts.",
        "errors": [],
        "warnings": "Unused variables/intro style from exact source terms, plus the expected one main-placeholder warning."
    },
    "recursive_audit": {
        "status": "complete" if audit_exit.get("exit_code") == 0 and "Conjecture44' depends on axioms:" in audit_text else "pending shared compiler availability",
        "log": record(audit) if audit.exists() else None,
        "command": json.loads((HERE / "import-audit-command.json").read_text())
                   if (HERE / "import-audit-command.json").exists() else None,
        "exit": json.loads((HERE / "import-audit-exit.json").read_text())
                if (HERE / "import-audit-exit.json").exists() else None,
        "diagnostic_source": record(HERE / "AuditImported.lean"),
        "checks": [{"declaration": name, "axioms": [x.strip() for x in ax.split(",")]}
                   for name, ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", audit_text)],
        "resource_scope": "Diagnostic command uses the exact resulting full-scope 4.33 artifact within leanworkflow-f8952ffa841e1be6.slice, MemoryMax=6GiB, shared nonblocking compiler flock and -j1. Check status/exit for actual completion; busy-lock attempts yield before starting Lean.",
        "interpretation": "Definitions must use only propext, Classical.choice, Quot.sound. main must include the registration placeholder and is not proof evidence."
    },
    "resource_observation": record(HERE / "resource-observation.txt"),
    "fresh_source_first_review": [record(ROOT / f) for f in [
        "docs/research/submission-statement-full-scope-independent-review.md",
        "docs/research/submission-statement-full-scope-independent-review.json"]],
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
        "Same-given-family native image-set specialization connection; no canonical matching normalization is assumed",
        "Exact concrete counterexample source port and disproof under checker version",
        "Real official catalogue/checker validation and statement-review acceptance"
    ]
}
(HERE / "receipt.json").write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n")
(ROOT / "docs/research/submission-statement-full-scope-evidence.json").write_text(
    json.dumps(receipt, ensure_ascii=False, indent=2) + "\n")
print(json.dumps({"candidate": receipt["candidate"],
                  "static_lint_ok": receipt["static_lint"]["result"]["ok"],
                  "audit": receipt["recursive_audit"]["status"]}, indent=2))
