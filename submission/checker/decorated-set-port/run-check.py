#!/usr/bin/env python3
"""One bounded, nonblocking checker-port call after explicit queue coordination."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('target', choices=['DecoratedBrauerMatchingSet', 'DecoratedSetAxiomAudit',
                                       'StatementRangeBridge', 'StatementRangeBridgeAxiomAudit'])
parser.add_argument('--coordination-ready', action='store_true')
parser.add_argument('--blocking-once', action='store_true')
args = parser.parse_args()
if not args.coordination_ready:
    raise SystemExit('No compiler launched: native and prior agent queue coordination is required.')
source = ROOT / ('BrauerCounterexample/DecoratedBrauerMatchingSet.lean'
                 if args.target == 'DecoratedBrauerMatchingSet' else args.target + '.lean')
source_hash = hashlib.sha256(source.read_bytes()).hexdigest()
for prior in (ROOT / 'logs').glob(args.target + '-attempt-*.json'):
    d = json.loads(prior.read_text())
    if d.get('exit_code') == 124 and d.get('source_sha256') == source_hash:
        raise SystemExit('No blind unchanged timeout retry; inspect bounded diagnostic and change justified source first.')
if args.blocking_once:
    assert args.target == 'DecoratedBrauerMatchingSet', 'Blocking authorization is for the single D export call only.'
    for prior in (ROOT / 'logs').glob(args.target + '-attempt-*.json'):
        assert not json.loads(prior.read_text()).get('blocking_once'), 'Preserve the authorized single blocking D attempt; no repeat.'
command_file = ROOT / 'commands' / (args.target + ('-blocking-once.json' if args.blocking_once else '.json'))
command = json.loads(command_file.read_text())
env = os.environ.copy()
path_file = ROOT / 'docs/provenance' / ('bridge-lean-path.txt' if args.target.startswith('StatementRange') else 'lean-path.txt')
env['LEAN_PATH'] = path_file.read_text().strip()
env['LEAN_SYSROOT'] = '/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.33.1'
env['LEAN_WORKFLOW_COMPILE_JOBS'] = '1'
assert 'v4.36' not in env['LEAN_PATH']
number = 1
while (ROOT / 'logs' / (args.target + f'-attempt-{number}.json')).exists():
    number += 1
log = ROOT / 'logs' / (args.target + f'-attempt-{number}.log')
time.sleep(2)  # yield a naturally free slot to any already-waiting native work
started = time.time()
with log.open('w') as stream:
    result = subprocess.run(command, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT)
record = {'target': args.target, 'source_sha256': source_hash, 'command': command,
          'cwd': str(ROOT), 'exit_code': result.returncode, 'elapsed_wall_seconds': time.time()-started,
          'log': str(log.relative_to(ROOT)), 'no_lean_compiler_started_if_exit75': result.returncode == 75,
          'blocking_once': args.blocking_once, 'lock_wait_limit_seconds': 600 if args.blocking_once else 0}
(ROOT / 'logs' / (args.target + f'-attempt-{number}.json')).write_text(json.dumps(record, indent=2)+'\n')
print(log.read_text(), end='')
print('exit', result.returncode)
if result.returncode:
    raise SystemExit(result.returncode)
if args.target.endswith('AxiomAudit'):
    pairs = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", log.read_text())
    assert pairs, 'No recursive axiom report found'
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    audits = []
    for name, values in pairs:
        axioms = [x.strip() for x in values.split(',') if x.strip()]
        assert set(axioms) <= allowed, (name, axioms)
        audits.append({'declaration': name, 'axioms': axioms})
    (ROOT / 'docs/provenance' / (args.target+'-result.json')).write_text(json.dumps(audits,indent=2)+'\n')
