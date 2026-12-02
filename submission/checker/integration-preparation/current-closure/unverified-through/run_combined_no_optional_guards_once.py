#!/usr/bin/env python3
"""One root-authorized, bounded check. No native files/state are modified."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CHECKER = ROOT / 'submission/checker'
sha = lambda b: hashlib.sha256(b).hexdigest()
source = HERE / 'CombinedRightCyclicPureThrough.NoOptionalGuards.lean'
prefix = CHECKER / 'algebra-port/development/NormalizedRightCyclicResultImmediateAXNoGuardsPrefix.lean'
through = HERE / 'Through79b.pure-applications.policy-draft.lean'
assert sha(source.read_bytes()) == '783a61fc7ffc9196b55790f343bc494b65afb6e3ee32a2067482ceb05afa9573'
assert sha(prefix.read_bytes()) == '4e48ef45a5ebf11685d99b2c1df66f1d95bac51fe80c4e90c9ea8b26f9d0a0e2'
assert source.read_text().startswith('import BrauerCounterexample.DecoratedBrauerMatchingSet\n' + prefix.read_text())
assert sha(through.read_bytes()) == '15c66030ed9dac27dafb6fa74e12b29f698cf250f443d4b1d1804eac5a54de8d'
assert (CHECKER / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.33.1'
manifest = json.loads((CHECKER / 'lake-manifest.json').read_text())
assert next(p['rev'] for p in manifest['packages'] if p['name'] == 'mathlib') == '0df444a360eaa60ab8c11dca51a86af692955474'
D = CHECKER / 'decorated-set-port/out/BrauerCounterexample/DecoratedBrauerMatchingSet.olean'
assert sha(D.read_bytes()) == 'e17bbb3d05d66e163a2a210ba2a3d15cd604aba4f486d31c99202c29438b729c'
complete_overlay_retry = sys.argv[1:] == ['--complete-overlay-retry']
assert not sys.argv[1:] or complete_overlay_retry
stem = 'combined-no-optional-guards-complete-overlay' if complete_overlay_retry else 'combined-no-optional-guards'
lean_path_file = 'combined-no-optional-guards-complete-lean-path.txt' if complete_overlay_retry else 'combined-no-optional-guards-lean-path.txt'
lean_path = (HERE / lean_path_file).read_text().strip()
if complete_overlay_retry:
    overlay = json.loads((HERE / 'complete-import-overlay-receipt.json').read_text())
    assert len(overlay['suppliers']) == 8
    for supplier in overlay['suppliers']:
        link = ROOT / supplier['link_path']
        assert link.is_symlink() and sha(link.read_bytes()) == supplier['sha256']
        assert link.resolve().is_relative_to(CHECKER)
imports = re.findall(r'^import (\S+)', source.read_text(), re.M)
bindings = {}
for module in imports:
    matches = [Path(p) / (module.replace('.', '/') + '.olean') for p in lean_path.split(':')]
    actual = next(p for p in matches if p.exists()).resolve()
    assert actual.is_relative_to(CHECKER) or actual.is_relative_to(Path('/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.33.1'))
    bindings[module] = {'path': str(actual), 'sha256': sha(actual.read_bytes())}
command = json.loads((HERE / 'combined-no-optional-guards-command.json').read_text())
assert '-o' not in command and '-j1' in command
record = {
    'status': 'running one authorized actual proof check',
    'authorization': ('root explicit corrected complete-overlay retry, 2026-12-02; unchanged783a, only LEAN_PATH repaired' if complete_overlay_retry else 'root explicit release after native15/15 verified, 2026-12-02; exact783a source only'),
    'started_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'command': command, 'source_sha256': sha(source.read_bytes()),
    'prefix_sha256': sha(prefix.read_bytes()), 'through_policy_sha256': sha(through.read_bytes()),
    'import_artifact_bindings': bindings,
    'shared_lock_wait_limit_seconds': 600, 'timeout_after_lock_seconds': 900,
    'no_export_requested': True, 'optional_examples_checked': False,
    'native_state_or_sources_changed': False,
}
started = HERE / (stem + '-started.json')
assert not started.exists(), 'one-shot check already launched; do not rerun without new root release'
started.write_text(json.dumps(record, indent=2) + '\n')
env = os.environ.copy()
env['LEAN_PATH'] = lean_path
env['LEAN_NUM_THREADS'] = '1'
env['LEAN_IMPORT_WORKERS'] = '1'
log = HERE / (stem + '.log')
begin = time.monotonic()
with log.open('w') as out:
    result = subprocess.run(command, cwd=HERE, env=env, stdout=out, stderr=subprocess.STDOUT)
elapsed = time.monotonic() - begin
output = log.read_text()
phases = re.findall(r'^(?:RCA_PHASE|PURE_THROUGH_PHASE) .+$', output, re.M)
axioms = re.findall(r'^(?:RCA_AXIOMS|PURE_THROUGH_AXIOMS) .+$', output, re.M)
root_ax = bool(re.search(r'^PURE_THROUGH_AXIOMS DecoratedThroughStringWithZeroBubble ', output, re.M))
complete = 'PURE_THROUGH_PHASE after_AX ' in output
record.update({
    'status': 'PASS' if result.returncode == 0 and root_ax and complete else 'NOT PASS',
    'exit_code': result.returncode, 'elapsed_wall_seconds_including_lock_wait': elapsed,
    'completed_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'durable_phases': phases, 'recursive_axiom_outputs': axioms,
    'actual_root_Through_Std3_gate_reached': root_ax,
    'full_exit0_and_root_Std3_passed': result.returncode == 0 and root_ax and complete,
    'diagnostic_error_lines': [line for line in output.splitlines() if re.search(r'error:|unexpected|failed|timed out', line, re.I)],
    'log_sha256': sha(log.read_bytes()),
})
(HERE / (stem + '-receipt.json')).write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({'status': record['status'], 'exit_code': result.returncode, 'elapsed_seconds': elapsed, 'last_phase': phases[-1] if phases else None}))
