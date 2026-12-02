#!/usr/bin/env python3
"""Prepare a policy-clean Through candidate; never claim kernel verification.

This is deliberately separate from the frozen native and core application
drafts. Removing irreducibility can affect elaboration, so its receipt remains
pending until the complete resulting source is checked at the checker pins.
"""
from pathlib import Path
import ast
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
source = HERE / 'Through79b.pure-applications.core-draft.lean'
raw = source.read_text()
sha = lambda b: hashlib.sha256(b).hexdigest()
assert sha(source.read_bytes()) == '0249a668029a802b92fa35ede1873280e18c900be58ebf8308a952702cd31d52'
removals = [
    ('import BrauerCounterexample.AdmissibleUndottedBubbleVanishes\n',
     'unused source import; exact compiled native dependency closure audit PASS'),
    ('set_option maxHeartbeats 2000000\n', 'replace global heartbeat limit by declaration-local limits'),
    ('set_option Elab.async false\n', 'development scheduling option absent from proof support'),
    ('attribute [local irreducible] _root_.AffineFrobeniusBrauerPresentation\n'
     '  _root_.RightTokenClosure _root_.DecoratedBrauerMatchingSet\n',
     'remove local irreducibility attribute; complete elaboration recheck required'),
]
audit_path = ROOT / 'evidence/proof-closure-audit/receipt.json'
audit = json.loads(audit_path.read_text())
assert audit['status'] == 'passed' and not audit['admissible_endpoint_used']
assert audit['native_credit_at_check'] == '79b700d31bae104f8a40e43c89084bbd7ef9e5c9ef1da43b1abed997251cc805'
text = raw
for old, _ in removals:
    assert text.count(old) == 1
    text = text.replace(old, '', 1)

# This source's declarations are explicitly inventoried, not parsed from proof
# indentation. Retain its pre-existing 4M wrapper for verticalLaws. Every other
# declaration gets exactly the original 2M limit, scoped to that declaration.
declaration = re.compile(r'^(?:(?:private|noncomputable) )*(?:theorem|def|abbrev|structure)\b', re.M)
starts = list(declaration.finditer(text))
assert len(starts) == 30, len(starts)
insertions = []
for m in starts:
    if text[:m.start()].endswith('set_option maxHeartbeats 4000000 in\n'):
        assert text[m.start():].startswith('private theorem verticalLaws ')
        continue
    position = m.start()
    # Move before a declaration doc comment, preserving its attachment.
    before = text[:position]
    if before.rstrip().endswith('-/'):
        comment_start = before.rfind('/--')
        if comment_start >= 0 and before[comment_start:].count('/-') == 1:
            position = comment_start
    insertions.append(position)
for position in reversed(insertions):
    text = text[:position] + 'set_option maxHeartbeats 2000000 in\n' + text[position:]

policy = ROOT / 'evidence/submission-policy/lint.py'
tree = ast.parse(policy.read_text())
selected = [n for n in tree.body if
    (isinstance(n, ast.FunctionDef) and n.name == 'strip_comments') or
    (isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'BANNED' for t in n.targets))]
ns = {'re': re, 'errors': []}
exec(compile(ast.Module(body=selected, type_ignores=[]), str(policy), 'exec'), ns)
code = ns['strip_comments'](text)
errors = list(ns['errors'])
for pattern in ns['BANNED']:
    if match := re.search(pattern, code):
        errors.append('forbidden: ' + repr(match.group(0)))
for match in re.finditer(r'\bset_option\s+([\w.]+)\s+(\S+)(\s+in\b)?', code):
    name, value, inside = match.group(1), match.group(2), match.group(3)
    if name not in ('maxHeartbeats', 'maxRecDepth', 'synthInstance.maxHeartbeats', 'synthInstance.maxSize') or not value.isdigit() or not inside:
        errors.append('forbidden option: ' + match.group(0))
assert not errors, errors
assert not re.search(r'\b(?:run_tac|Lean|IO|attribute|unsafe|native_decide|axiom)\b', code)

# Public endpoint statement is byte-identical to the frozen core draft.
marker = 'theorem DecoratedThroughStringWithZeroBubble : ('
tail = lambda s: s.split(marker, 1)[1].split('\n) :=\n', 1)[0]
assert tail(raw) == tail(text)
output = HERE / 'Through79b.pure-applications.policy-draft.lean'
output.write_text(text)
record = {
    'status': 'prepared source only; complete checker-version kernel/Std3 audit PENDING',
    'native_source_sha256': '79b700d31bae104f8a40e43c89084bbd7ef9e5c9ef1da43b1abed997251cc805',
    'core_source_sha256': sha(source.read_bytes()),
    'policy_source_sha256': sha(output.read_bytes()),
    'policy_source_path': str(output.relative_to(ROOT)),
    'removed_commands': [{'text': old, 'reason': reason} for old, reason in removals],
    'declarations_inventoried': len(starts),
    'new_declaration_local_heartbeat_limits': len(insertions),
    'original_declaration_local_4M_limit_retained': True,
    'public_endpoint_statement_byte_identical': True,
    'official_policy_pattern_scan_passed': True,
    'official_full_lint_claimed': False,
    'local_irreducibility_removed_requires_reelaboration': True,
    'kernel_checked': False,
    'source_imports_are_development_support_only': True,
    'final_site_source_emitted': False,
    'native_state_or_canonical_source_changed': False,
    'unused_Admissible_import_omission_native_audit': {
        'path': str(audit_path.relative_to(ROOT)), 'sha256': sha(audit_path.read_bytes()),
        'native_scope_unchanged': True,
    },
}
(HERE / 'Through79b.policy-draft-receipt.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({'sha256': record['policy_source_sha256'], 'declarations': len(starts), 'status': record['status']}))
