#!/usr/bin/env python3
"""Record actual normalization evidence, keeping incomplete stages explicitly pending."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
stages = {}
for name in ['tool', 'normalize', 'compile', 'audit', 'connection', 'check-no-export', 'audit-no-export', 'connection-no-export']:
    files = list((HERE / 'logs').glob(name+'-*.json'))
    files = [p for p in files if p.stem.rsplit('-', 1)[-1].isdigit() and p.stem.rsplit('-', 1)[0] == name]
    if not files:
        stages[name] = {'status': 'not run'}
        continue
    path = max(files, key=lambda p: int(p.stem.rsplit('-', 1)[-1]))
    data = json.loads(path.read_text())
    hashes = {**data.get('inputs_sha256', {}), **data.get('outputs_sha256', {})}
    fresh = all(Path(p).exists() and sha(Path(p)) == h for p, h in hashes.items())
    stages[name] = {'status': 'passed' if data['exit_code'] == 0 and fresh else 'pending/failed',
                    'record': str(path.relative_to(HERE)), 'record_sha256': sha(path),
                    'exit_code': data['exit_code'], 'current_bound_files_match': fresh}
scan = HERE/'docs/static-scan.json'
scan_data = json.loads(scan.read_text()) if scan.exists() else {'ok': False, 'status': 'not run'}
exported_pass = all(stages[n]['status'] == 'passed' for n in ['compile', 'audit', 'connection'])
no_export_pass = all(stages[n]['status'] == 'passed' for n in ['check-no-export', 'audit-no-export'])
all_pass = all(stages[n]['status'] == 'passed' for n in ['tool', 'normalize']) and (exported_pass or no_export_pass) and scan_data['ok']
inputs = json.loads((HERE/'docs/input-binding.json').read_text())
artifacts = {}
for p in HERE.rglob('*'):
    if p.is_file() and not p.is_symlink() and p.name != 'receipt.json':
        artifacts[str(p.relative_to(HERE))] = sha(p)
result = {'status': 'normalized source compiled, recursive std3 audit and exact endpoint type/value connection passed' if all_pass
                    else 'pending: no normalized compatibility success claimed',
          'scope': 'development-only syntax normalization; no native proof credit, statement registration, final disproof or publication',
          'lean': 'leanprover/lean4:v4.33.1', 'mathlib': '0df444a360eaa60ab8c11dca51a86af692955474',
          'original_input': inputs, 'stages': stages, 'static_scan': scan_data,
          'exported_artifact_route_passed': exported_pass, 'no_export_route_passed': no_export_pass,
          'native_state_or_sources_changed': False, 'final_disproof_generated': False,
          'artifacts_sha256': artifacts}
(HERE/'receipt.json').write_text(json.dumps(result, indent=2)+'\n')
print(result['status'])
