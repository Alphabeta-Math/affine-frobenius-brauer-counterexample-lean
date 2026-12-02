#!/usr/bin/env python3
"""Assemble no-export development diagnostics from exact normalized support bytes."""
from pathlib import Path
import hashlib
import json
HERE = Path(__file__).resolve().parent
source = (HERE/'normalized/BrauerCounterexample/RightTokenClosure.lean').read_text()
scan = json.loads((HERE/'docs/static-scan.json').read_text())
assert scan['ok'] and scan['source_sha256'] == hashlib.sha256(source.encode()).hexdigest()
assert scan.get('scanner_sha256') == hashlib.sha256((HERE/'check_source.py').read_bytes()).hexdigest()
connection = (HERE/'Connection.lean').read_text().removeprefix('import BrauerCounterexample.RightTokenClosure\n')
(HERE/'diagnostics').mkdir(exist_ok=True)
outputs = {
    'diagnostics/ClosedAudit.lean': 'import tool.Normalize\n' + source + '\n\n' + connection + '\n\n#audit_current_right\n',
    'diagnostics/ClosedConnection.lean': source + '\n\n' + connection,
}
for name, body in outputs.items():
    (HERE/name).write_text(body)
(HERE/'docs/no-export-diagnostic-binding.json').write_text(json.dumps({
    'normalized_source_sha256': hashlib.sha256(source.encode()).hexdigest(),
    'connection_source_sha256': hashlib.sha256((HERE/'Connection.lean').read_bytes()).hexdigest(),
    'outputs_sha256': {name: hashlib.sha256(body.encode()).hexdigest() for name, body in outputs.items()},
    'scope': 'development diagnostics only; no final proof or native credit',
    'closed_audit_includes_exact_accepted_type_and_value_connection': True,
}, indent=2)+'\n')
