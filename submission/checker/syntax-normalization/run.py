#!/usr/bin/env python3
"""Development-only checker commands: nonblocking shared compiler lock, no native edits."""
import argparse
import json
import hashlib
import os
from pathlib import Path
import subprocess
import time

HERE = Path(__file__).resolve().parent
CHECKER = HERE.parent
LEAN = Path('/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean')
parser = argparse.ArgumentParser()
parser.add_argument('target', choices=['tool', 'normalize', 'normalize-support', 'compile', 'audit', 'audit-original', 'connection', 'check-no-export', 'audit-no-export', 'connection-no-export'])
args = parser.parse_args()
if args.target in ['normalize', 'normalize-support']:
    records = []
    for p in (HERE / 'logs').glob('tool-*.json'):
        if p.stem.rsplit('-', 1)[-1].isdigit():
            data = json.loads(p.read_text())
            if data['exit_code'] == 0:
                records.append((int(p.stem.rsplit('-', 1)[-1]), data))
    if not records:
        raise SystemExit('BLOCKED: no successful normalizer tool build')
    data = max(records)[1]
    path = HERE / 'tool/Normalize.lean'
    if data['inputs_sha256'].get(str(path)) != hashlib.sha256(path.read_bytes()).hexdigest():
        raise SystemExit('BLOCKED: normalizer source changed since its successful build')
flags = {
    'tool': ['-o', 'tool/Normalize.olean', 'tool/Normalize.lean'],
    'normalize': ['tool/Run.lean'],
    'normalize-support': ['tool/RunSupport.lean'],
    'compile': ['--root=normalized', '-o', 'out/BrauerCounterexample/RightTokenClosure.olean', 'normalized/BrauerCounterexample/RightTokenClosure.lean'],
    'audit': ['-o', 'out/Audit.olean', 'Audit.lean'],
    'audit-original': ['-o', 'out/AuditOriginal.olean', 'Audit.lean'],
    'connection': ['-o', 'out/Connection.olean', 'Connection.lean'],
    'check-no-export': ['--root=normalized', 'normalized/BrauerCounterexample/RightTokenClosure.lean'],
    'audit-no-export': ['diagnostics/ClosedAudit.lean'],
    'connection-no-export': ['diagnostics/ClosedConnection.lean'],
}[args.target]
command = ['systemd-run', '--user', '--scope', '--quiet', '--slice=leanworkflow-f8952ffa841e1be6.slice',
           'flock', '-n', '-E', '75', '/run/user/1000/leanworkflow-f8952ffa841e1be6.compile.lock',
           'timeout', '--signal=TERM', '--kill-after=10s', '15m' if args.target == 'compile' else ('180s' if args.target.endswith('no-export') else '120s'),
           str(LEAN), '-j1', *flags]
env = os.environ.copy()
upstream = (CHECKER / 'algebra-port/docs/provenance/lean-path.txt').read_text().strip()
# The normalized module is loaded first only for the separate audit; no original Right artifact then.
env['LEAN_PATH'] = ':'.join(([str(HERE / 'out')] if args.target in ['audit', 'connection'] else []) + [str(HERE), upstream])
if args.target == 'audit-original':
    env['RIGHT_AUDIT_OUTPUT'] = 'docs/recursive-axioms-original.json'
number = 1
while (HERE / f'logs/{args.target}-{number}.json').exists():
    number += 1
log = HERE / f'logs/{args.target}-{number}.log'
(HERE / f'commands/{args.target}.json').write_text(json.dumps(command, indent=2) + '\n')
input_files = {
    'tool': [HERE / 'tool/Normalize.lean'],
    'normalize': [HERE / 'tool/Run.lean', HERE / 'tool/Normalize.olean', CHECKER / 'algebra-port/BrauerCounterexample/RightTokenClosure.lean'],
    'normalize-support': [HERE / 'tool/RunSupport.lean', HERE / 'tool/Normalize.olean', CHECKER / 'integration-preparation/current-closure/inputs-manifest.json'],
    'compile': [HERE / 'normalized/BrauerCounterexample/RightTokenClosure.lean', CHECKER / 'algebra-port/out/BrauerCounterexample/AffineFrobeniusBrauerPresentation.olean'],
    'audit': [HERE / 'Audit.lean', HERE / 'out/BrauerCounterexample/RightTokenClosure.olean'],
    'audit-original': [HERE / 'Audit.lean', CHECKER / 'algebra-port/out/BrauerCounterexample/RightTokenClosure.olean'],
    'connection': [HERE / 'Connection.lean', HERE / 'out/BrauerCounterexample/RightTokenClosure.olean'],
    'check-no-export': [HERE / 'normalized/BrauerCounterexample/RightTokenClosure.lean'],
    'audit-no-export': [HERE / 'diagnostics/ClosedAudit.lean', HERE / 'tool/Normalize.olean'],
    'connection-no-export': [HERE / 'diagnostics/ClosedConnection.lean'],
}[args.target]
if args.target == 'normalize-support':
    support = json.loads((CHECKER / 'integration-preparation/current-closure/inputs-manifest.json').read_text())
    project = CHECKER.parents[1]
    input_files += [project / r['snapshot_path'] for r in support['modules'] if 'snapshot_path' in r]
inputs = {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in input_files}
started = time.time()
time.sleep(2)  # Give queued native workers first chance.
with log.open('w') as stream:
    result = subprocess.run(command, cwd=HERE, env=env, stdout=stream, stderr=subprocess.STDOUT)
output_files = {
    'tool': [HERE / 'tool/Normalize.olean'],
    'normalize': [HERE / 'normalized/BrauerCounterexample/RightTokenClosure.lean', HERE / 'docs/edits.json'],
    'normalize-support': [],
    'compile': [HERE / 'out/BrauerCounterexample/RightTokenClosure.olean'],
    'audit': [HERE / 'out/Audit.olean', HERE / 'docs/recursive-axioms.json'],
    'audit-original': [HERE / 'out/AuditOriginal.olean', HERE / 'docs/recursive-axioms-original.json'],
    'connection': [HERE / 'out/Connection.olean'],
    'check-no-export': [],
    'audit-no-export': [HERE / 'docs/recursive-axioms-no-export.json'],
    'connection-no-export': [],
}[args.target]
if args.target == 'normalize-support':
    output_files = [project / r[k] for r in support['modules'] if 'snapshot_path' in r for k in ['normalized_path', 'edits_path']]
outputs = {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in output_files if result.returncode == 0 and p.exists()}
record = {'target': args.target, 'command': command, 'cwd': str(HERE), 'LEAN_PATH': env['LEAN_PATH'],
          'exit_code': result.returncode, 'wall_seconds_including_native_priority_delay': time.time() - started,
          'inputs_sha256': inputs, 'outputs_sha256': outputs, 'no_compiler_launched_when_busy': result.returncode == 75,
          'log': str(log.relative_to(HERE)), 'resource_scope': 'shared 6GiB native slice, -j1, nonblocking shared compiler flock'}
(HERE / f'logs/{args.target}-{number}.json').write_text(json.dumps(record, indent=2) + '\n')
print(log.read_text(), end='')
print('exit:', result.returncode)
raise SystemExit(result.returncode)
