#!/usr/bin/env python3
"""Assemble complete actual proof support, without a terminal OMA declaration.

All native credits are checked, but normalized/pure source compatibility is
still a separate kernel obligation. This script never labels the output checked.
"""
from pathlib import Path
import ast
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sha = lambda b: hashlib.sha256(b).hexdigest()
manifest = json.loads((HERE / 'inputs-manifest.json').read_text())
state = json.loads((ROOT / 'state.json').read_text())
audit_path = ROOT / 'evidence/proof-closure-audit/receipt.json'
audit = json.loads(audit_path.read_text())
assert audit['status'] == 'passed' and not audit['admissible_endpoint_used']
rows = {row['id']: row for row in manifest['modules']}
earlier_support = {row['id']: row for row in json.loads((HERE / 'support-source-receipt.json').read_text())['modules']}
order = [name for name in manifest['dependency_order'] if name != 'AdmissibleUndottedBubbleVanishes']
assert len(order) == 12 and order[-1] == 'RefutationOfThePrintedUniversalConjecture'
policy_receipts = {
    'DecoratedThroughStringWithZeroBubble': HERE / 'unverified-through/Through79b.policy-draft-receipt.json',
    'RefutationOfThePrintedUniversalConjecture': HERE / 'refutation-pure/pure-source-preparation.json',
}
selected = {}
for name in order:
    native = ROOT / 'BrauerCounterexample' / (name + '.lean')
    assert sha(native.read_bytes()) == state['proved'][name]
    if name == 'SymmetricInvolutiveFrobeniusData':
        continue
    if name in policy_receipts:
        receipt = json.loads(policy_receipts[name].read_text())
        native_credit = receipt.get('native_source_sha256', receipt.get('native_credit_sha256'))
        assert native_credit == state['proved'][name]
        source = ROOT / receipt['policy_source_path']
        assert sha(source.read_bytes()) == receipt['policy_source_sha256']
        assert receipt['public_endpoint_statement_byte_identical']
    else:
        row = rows[name]
        assert row['native_credit'] == state['proved'][name]
        source = ROOT / row['normalized_path']
        assert sha(source.read_bytes()) == earlier_support[name]['normalized_source_sha256']
    selected[name] = source

scanner = ROOT / 'evidence/submission-policy/lint.py'
tree = ast.parse(scanner.read_text())
nodes = [node for node in tree.body if
    (isinstance(node, ast.FunctionDef) and node.name == 'strip_comments') or
    (isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'BANNED' for t in node.targets))]
ns = {'re': re, 'errors': []}
exec(compile(ast.Module(body=nodes, type_ignores=[]), str(scanner), 'exec'), ns)
chunks = []
bindings = []
for name, source in selected.items():
    body = source.read_text()
    imports = re.findall(r'^import (\S+)\s*$', body, re.M)
    assert all(imp == 'Mathlib' or imp.startswith('Mathlib.') or
        (imp.startswith('BrauerCounterexample.') and imp.rsplit('.', 1)[1] in order) for imp in imports), (name, imports)
    body = re.sub(r'^import \S+\s*\n', '', body, flags=re.M)
    chunks.append('/- Actual native proof support: ' + name + '; prepared source SHA256 ' + sha(source.read_bytes()) + ' -/\n' + body)
    bindings.append({'id': name, 'source_path': str(source.relative_to(ROOT)),
        'source_sha256': sha(source.read_bytes()), 'native_credit_sha256': state['proved'][name],
        'accepted_type_sha256': sha(state['translations'][name]['type'].encode()),
        'original_imports': imports})
aliases = '''/- Transparent reuse of the exact public permitted data and source quotient. -/
noncomputable abbrev SymmetricInvolutiveFrobeniusData :=
  @OMA.S_arxiv_2403_09103.SymmetricInvolutiveFrobeniusData

noncomputable abbrev AffineFrobeniusBrauerPresentation :=
  @OMA.S_arxiv_2403_09103.AffineFrobeniusBrauerPresentation

'''
body = '/- COMPLETE SOURCE DRAFT. Actual checker-version elaboration remains obligatory. -/\n\n' + aliases + '\n'.join(chunks)
code = ns['strip_comments'](body)
errors = list(ns['errors'])
for pattern in ns['BANNED']:
    if match := re.search(pattern, code):
        errors.append('forbidden: ' + repr(match.group(0)))
for match in re.finditer(r'\bset_option\s+([\w.]+)\s+(\S+)(\s+in\b)?', code):
    name, value, inside = match.group(1), match.group(2), match.group(3)
    if name not in ('maxHeartbeats', 'maxRecDepth', 'synthInstance.maxHeartbeats', 'synthInstance.maxSize') or not value.isdigit() or not inside:
        errors.append('forbidden option: ' + match.group(0))
assert not errors, errors
assert not re.search(r'\b(?:MackeyDiagrams|RegularInductionGroupDotAndInverseBend|TokenClosureFactorsThroughCommutatorQuotient|OMA\.disproof)\b', code)
assert not any(token in code for token in ('✝', '⊗ₛ', '≫ₛ'))
outputs = {}
for mode, module in [('development', 'Statement'), ('canonical', 'OMAStatements.S_arxiv_2403_09103')]:
    text = 'import ' + module + '\nimport Mathlib\n\n' + body
    assert len(text.encode()) < 512 * 1024
    path = HERE / 'drafts' / ('Support.closed.' + mode + '.lean')
    path.write_text(text)
    outputs[str(path.relative_to(ROOT))] = {'sha256': sha(path.read_bytes()), 'bytes': len(path.read_bytes()), 'kernel_checked': False}
record = {
    'status': 'complete source preparation only; combined checker kernel and Std3 verification PENDING',
    'dependency_order': order, 'modules': bindings, 'native_credits_bound': True,
    'unused_Admissible_omitted_using_native_audit': {'path': str(audit_path.relative_to(ROOT)), 'sha256': sha(audit_path.read_bytes())},
    'public_data_and_quotient_reused_transparently': True,
    'complete_actual_D_preserved': True, 'all_Through_and_Refutation_helpers_retained': True,
    'owner_regular_or_cocenter_endpoint_emitted': False, 'banned_syntax_scan_passed': True,
    'terminal_OMA_disproof_emitted': False, 'final_closed_root_guard_remains_mandatory': True,
    'official_lint_claimed': False, 'native_state_or_canonical_sources_changed': False,
    'compiler_launched': False, 'outputs': outputs,
}
(HERE / 'closed-support-source-receipt.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({'outputs': outputs, 'status': record['status']}))
