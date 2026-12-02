#!/usr/bin/env python3
"""Prepare the actual proof check, keeping optional examples in a fragment.

Usage: prepare_combined_no_optional_guards_check.py PREFIX_PATH PREFIX_SHA256
The named prefix must already have been prepared by the checker-cyclic worker.
No compiler or state transition is launched here.
"""
from pathlib import Path
import hashlib
import json
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CHECKER = ROOT / 'submission/checker'
sha = lambda b: hashlib.sha256(b).hexdigest()
assert len(sys.argv) == 3, __doc__
prefix = Path(sys.argv[1]).resolve()
assert prefix.is_relative_to(CHECKER / 'algebra-port')
assert sha(prefix.read_bytes()) == sys.argv[2]
assert not re.search(r'^\s*example\b', prefix.read_text(), re.M)
through = HERE / 'Through79b.pure-applications.policy-draft.lean'
policy = json.loads((HERE / 'Through79b.policy-draft-receipt.json').read_text())
assert sha(through.read_bytes()) == policy['policy_source_sha256']
assert policy['public_endpoint_statement_byte_identical']
state = json.loads((ROOT / 'state.json').read_text())
endpoint = 'DecoratedThroughStringWithZeroBubble'
assert state['proved'][endpoint] == policy['native_source_sha256']
accepted = state['translations'][endpoint]['type']

def phase(name):
    return ('\nrun_cmd do\n'
            '  Lean.Elab.Command.liftIO do\n'
            f'    IO.eprintln s!"PURE_THROUGH_PHASE {name} {{(← IO.monoMsNow)}}"\n'
            '    (← IO.getStderr).flush\n\n')

axiom_check = ('\nrun_cmd do\n'
    f'  let axioms ← Lean.collectAxioms `{endpoint}\n'
    '  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]\n'
    '  unless axioms.all (fun name => permitted.contains name) do\n'
    f'    throwError "Unexpected recursive axioms for {endpoint}: {{axioms}}"\n'
    '  Lean.Elab.Command.liftIO do\n'
    f'    IO.eprintln s!"PURE_THROUGH_AXIOMS {endpoint} {{axioms}}"\n'
    '    (← IO.getStderr).flush\n')
body = re.sub(r'^import \S+\s*\n', '', through.read_text(), flags=re.M)
assert not re.search(r'^\s*example\b', body, re.M)
candidate = ('import BrauerCounterexample.DecoratedBrauerMatchingSet\n' +
    prefix.read_text() + phase('before_declarations') + body +
    phase('after_declarations') + axiom_check + phase('after_AX'))
path = HERE / 'CombinedRightCyclicPureThrough.NoOptionalGuards.lean'
path.write_text(candidate)
fragment = HERE / 'ThroughAcceptedType.optional-diagnostic.fragment.lean'
fragment.write_text('/- OPTIONAL diagnostic fragment: append only after the actual proof source.\n'
    'Its example repeats the registered endpoint type and is not proof support. -/\n' +
    phase('before_optional_exact_accepted_type_guard') +
    'set_option maxHeartbeats 2000000 in\nexample : (\n' + accepted + '\n) :=\n' +
    '  without_expected_type (@DecoratedThroughStringWithZeroBubble)\n' +
    phase('after_optional_exact_accepted_type_guard'))
lean_path = ((CHECKER / 'decorated-set-port/out').as_posix() + ':' +
    (CHECKER / 'algebra-port/docs/provenance/lean-path.txt').read_text().strip())
(HERE / 'combined-no-optional-guards-lean-path.txt').write_text(lean_path + '\n')
command = ['systemd-run', '--user', '--scope', '--quiet',
    '--slice=leanworkflow-f8952ffa841e1be6.slice', '/usr/bin/time', '-v',
    'flock', '-w', '600', '-E', '75',
    '/run/user/1000/leanworkflow-f8952ffa841e1be6.compile.lock',
    'timeout', '--signal=TERM', '--kill-after=10s', '900s',
    '/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean',
    '-j1', path.as_posix()]
(HERE / 'combined-no-optional-guards-command.json').write_text(json.dumps(command, indent=2) + '\n')
record = {
    'status': 'prepared only; explicit root release required before compiler launch',
    'source_path': str(path.relative_to(ROOT)), 'source_sha256': sha(path.read_bytes()),
    'prefix_path': str(prefix.relative_to(ROOT)), 'prefix_sha256': sha(prefix.read_bytes()),
    'through_policy_source_sha256': sha(through.read_bytes()),
    'native_Through_credit_sha256': state['proved'][endpoint],
    'accepted_Through_type_sha256': sha(accepted.encode()),
    'optional_Through_guard_path': str(fragment.relative_to(ROOT)),
    'optional_Through_guard_sha256': sha(fragment.read_bytes()),
    'optional_diagnostic_examples_present_in_main_candidate': False,
    'actual_proof_body_or_statement_omitted': False,
    'recursive_Std3_checks_retained': True,
    'final_closed_OMA_root_guard_remains_mandatory': True,
    'checker_pins': 'lean4.33.1/mathlib0df444a360eaa60ab8c11dca51a86af692955474',
    'D_4_33_artifact_sha256': sha((CHECKER / 'decorated-set-port/out/BrauerCounterexample/DecoratedBrauerMatchingSet.olean').read_bytes()),
    'shared_lock_wait_limit_seconds': 600, 'timeout_after_lock_seconds': 900,
    'compiler_launched': False, 'no_export_requested': True,
    'native_state_or_canonical_sources_changed': False, 'final_site_source_emitted': False,
}
(HERE / 'combined-no-optional-guards-preparation.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({'source_sha256': record['source_sha256'], 'status': record['status']}))
