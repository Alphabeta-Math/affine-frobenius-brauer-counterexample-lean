#!/usr/bin/env python3
"""Prepare one bounded Right+Cyclic+pure Through check; do not launch Lean."""
from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CHECKER = ROOT / 'submission/checker'
sha = lambda b: hashlib.sha256(b).hexdigest()
prefix = CHECKER / 'algebra-port/development/NormalizedRightCyclicResultImmediateAXGuardsPrefix.lean'
assert sha(prefix.read_bytes()) == 'deda7791f9dd07ad04732e1db67c759b328c2af8fac728442b6311f7591aca3d'
through = HERE / 'Through79b.pure-applications.policy-draft.lean'
policy_receipt = json.loads((HERE / 'Through79b.policy-draft-receipt.json').read_text())
assert sha(through.read_bytes()) == policy_receipt['policy_source_sha256']
assert policy_receipt['public_endpoint_statement_byte_identical']
state = json.loads((ROOT / 'state.json').read_text())
endpoint = 'DecoratedThroughStringWithZeroBubble'
assert state['proved'][endpoint] == policy_receipt['native_source_sha256']
accepted = state['translations'][endpoint]['type']

def phase(name):
    return ('\nrun_cmd do\n'
            '  Lean.Elab.Command.liftIO do\n'
            f'    IO.eprintln s!"PURE_THROUGH_PHASE {name} {{(← IO.monoMsNow)}}"\n'
            '    (← IO.getStderr).flush\n\n')

def ax(name):
    return ('\nrun_cmd do\n'
            f'  let axioms ← Lean.collectAxioms `{name}\n'
            '  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]\n'
            '  unless axioms.all (fun name => permitted.contains name) do\n'
            f'    throwError "Unexpected recursive axioms for {name}: {{axioms}}"\n'
            '  Lean.Elab.Command.liftIO do\n'
            f'    IO.eprintln s!"PURE_THROUGH_AXIOMS {name} {{axioms}}"\n'
            '    (← IO.getStderr).flush\n')

body = re.sub(r'^import \S+\s*\n', '', through.read_text(), flags=re.M)
assert not re.search(r'^import ', body, flags=re.M)
candidate = ('import BrauerCounterexample.DecoratedBrauerMatchingSet\n' +
             prefix.read_text() + phase('before_declarations') + body +
             phase('after_declarations') + ax(endpoint) + phase('after_AX') +
             'set_option maxHeartbeats 2000000 in\n' +
             'example : (\n' + accepted + '\n) :=\n' +
             '  without_expected_type (@DecoratedThroughStringWithZeroBubble)\n' +
             phase('after_exact_accepted_type_guard'))
path = HERE / 'CombinedRightCyclicPureThrough.lean'
path.write_text(candidate)
lean_path = ((CHECKER / 'decorated-set-port/out').as_posix() + ':' +
             (CHECKER / 'algebra-port/docs/provenance/lean-path.txt').read_text().strip())
(HERE / 'combined-check-lean-path.txt').write_text(lean_path + '\n')
command = [
    'systemd-run', '--user', '--scope', '--quiet',
    '--slice=leanworkflow-f8952ffa841e1be6.slice',
    '/usr/bin/time', '-v', 'flock', '-w', '600', '-E', '75',
    '/run/user/1000/leanworkflow-f8952ffa841e1be6.compile.lock',
    'timeout', '--signal=TERM', '--kill-after=10s', '900s',
    '/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean',
    '-j1', path.as_posix(),
]
(HERE / 'combined-check-command.json').write_text(json.dumps(command, indent=2) + '\n')
record = {
    'status': 'prepared only; root authorization and Right+Cyclic prefix PASS required before launch',
    'source_sha256': sha(path.read_bytes()),
    'prefix_source_sha256': sha(prefix.read_bytes()),
    'through_policy_source_sha256': sha(through.read_bytes()),
    'native_Through_credit_sha256': state['proved'][endpoint],
    'accepted_Through_type_sha256': sha(accepted.encode()),
    'checker_pins': 'lean4.33.1/mathlib0df444a360eaa60ab8c11dca51a86af692955474',
    'actual_D_4_33_artifact_sha256': sha((CHECKER / 'decorated-set-port/out/BrauerCounterexample/DecoratedBrauerMatchingSet.olean').read_bytes()),
    'shared_lock_wait_limit_seconds': 600,
    'candidate_timeout_after_lock_seconds': 900,
    'no_export_requested': True,
    'compiler_launched': False,
    'native_state_or_canonical_sources_changed': False,
    'final_site_source_emitted': False,
}
(HERE / 'combined-check-preparation.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({'source_sha256': record['source_sha256'], 'status': record['status']}))
