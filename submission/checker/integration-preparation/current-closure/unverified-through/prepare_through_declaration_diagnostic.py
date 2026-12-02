#!/usr/bin/env python3
"""Prepare synchronous per-declaration diagnostics; never launch a compiler.

Forcing each declaration's recursive axiom traversal prevents asynchronous
proof elaboration from making a mere source-position marker misleading.
These development-only commands never enter final proof support.
"""
from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
sha = lambda b: hashlib.sha256(b).hexdigest()
through = HERE / 'Through79b.pure-applications.policy-draft.lean'
assert sha(through.read_bytes()) == '15c66030ed9dac27dafb6fa74e12b29f698cf250f443d4b1d1804eac5a54de8d'
combined = HERE / 'CombinedRightCyclicPureThrough.NoOptionalGuards.lean'
assert sha(combined.read_bytes()) == '783a61fc7ffc9196b55790f343bc494b65afb6e3ee32a2067482ceb05afa9573'
body = re.sub(r'^import \S+\s*\n', '', through.read_text(), flags=re.M)
assert combined.read_text().count(body) == 1
wrappers = list(re.finditer(r'^set_option maxHeartbeats \d+ in\n', body, re.M))
assert len(wrappers) == 30
declaration = re.compile(r'^(?:(?:private|noncomputable) )*(?:theorem|def|abbrev|structure)\s+(\w+)', re.M)
chunks = []
rows = []

def diagnostic(name, code):
    return ('\nrun_cmd do\n' + code +
        '  Lean.Elab.Command.liftIO do\n' +
        f'    IO.eprintln s!"PURE_THROUGH_DECL {name} {{(← IO.monoMsNow)}}"\n' +
        '    (← IO.getStderr).flush\n\n')

for index, wrapper in enumerate(wrappers):
    stop = wrappers[index + 1].start() if index + 1 < len(wrappers) else len(body)
    chunk = body[wrapper.start():stop]
    matches = list(declaration.finditer(chunk))
    assert len(matches) == 1
    name = matches[0].group(1)
    full_name = name if name == 'DecoratedThroughStringWithZeroBubble' else 'ThroughStringWitness.' + name
    before = diagnostic('before_' + name, '')
    # Double quotation resolves private declaration aliases in this module.
    force = ('  let axioms ← Lean.collectAxioms ``' + full_name + '\n'
        '  let permitted : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]\n'
        '  unless axioms.all (fun name => permitted.contains name) do\n'
        f'    throwError "Unexpected recursive axioms for {full_name}: {{axioms}}"\n')
    after = diagnostic('after_forced_' + name, force)
    chunks.extend([before, chunk, after])
    rows.append({'name': full_name, 'unchanged_source_chunk_sha256': sha(chunk.encode()),
        'original_start': wrapper.start(), 'original_stop': stop,
        'recursive_Std3_traversal_forces_value_before_after_marker': True})
instrumented_body = body[:wrappers[0].start()] + ''.join(chunks)
source = combined.read_text().replace(body, instrumented_body, 1)
output = HERE / 'CombinedRightCyclicPureThrough.DeclarationDiagnostic.lean'
output.write_text(source)
record = {'status': 'prepared source diagnostic only; no compiler authorized/launched',
    'source_sha256': sha(output.read_bytes()),
    'base_combined_source_sha256': sha(combined.read_bytes()),
    'unchanged_policy_Through_sha256': sha(through.read_bytes()),
    'declarations': rows, 'actual_Through_proof_chunks_byte_identical': True,
    'optional_type_examples_added': False, 'final_site_source_changed': False,
    'Lean_Meta_IO_diagnostics_development_only': True}
(HERE / 'through-declaration-diagnostic-preparation.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({'source_sha256': record['source_sha256'], 'declarations': len(rows), 'status': record['status']}))
