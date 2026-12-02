#!/usr/bin/env python3
"""Freeze credited Refutation and prepare ordinary-term/policy source drafts.

Source preparation only. Both metaprogram replacements and removal of local
irreducibility require actual checker-version elaboration before use.
"""
from pathlib import Path
import ast
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sha = lambda b: hashlib.sha256(b).hexdigest()
endpoint = 'RefutationOfThePrintedUniversalConjecture'
source = ROOT / 'BrauerCounterexample' / (endpoint + '.lean')
expected = '85c31e871b569d22ccc00bfaf5e8b72f3736452c159bfd5b8a18f6b96776d6a0'
state = json.loads((ROOT / 'state.json').read_text())
assert sha(source.read_bytes()) == state['proved'][endpoint] == expected
raw = source.read_text()
snapshot = HERE / (expected + '.lean')
if snapshot.exists():
    assert snapshot.read_bytes() == source.read_bytes()
else:
    snapshot.write_bytes(source.read_bytes())
lines = raw.splitlines(keepends=True)
blocks = []
i = 0
while i < len(lines):
    match = re.match(r'^(\s*)run_tac do\s*$', lines[i].rstrip('\n'))
    if not match:
        i += 1
        continue
    start = i
    indent = len(match.group(1))
    i += 1
    while i < len(lines):
        if lines[i].strip() and len(lines[i]) - len(lines[i].lstrip()) <= indent:
            break
        i += 1
    blocks.append((start, i, indent, ''.join(lines[start:i])))
assert len(blocks) == 2
assert 'Lean.mkFVar value' in blocks[0][3] and '`nativeZeroMember' in blocks[0][3]
assert '#[concrete, counterexample, Lean.mkConst ``refutationConcreteProof,' in blocks[1][3]
assert blocks[1][3].rstrip().endswith('(Lean.Meta.mkExpectedPropHint proof target))')
expressions = [
    'nativeZeroMember',
    '@And.intro refutationConcrete (¬ refutationBasisForAll) refutationConcreteProof refutationDisproof',
]
parts = []
changes = []
cursor = 0
for index, ((start, stop, indent, old), expression) in enumerate(zip(blocks, expressions)):
    parts.extend(lines[cursor:start])
    replacement = ' ' * indent + 'exact (without_expected_type (' + expression + '))' + (')' if index == 1 else '') + '\n'
    parts.append(replacement)
    cursor = stop
    changes.append({'source_line': start + 1, 'old_block_sha256': sha(old.encode()),
                    'ordinary_replacement': replacement.strip(),
                    'kind': 'same proof term with ordinary Lean syntax; expected target inferred only at exact'})
parts.extend(lines[cursor:])
core = ''.join(parts)
assert not re.search(r'\b(?:run_tac|Lean\.)', core)
core_path = HERE / 'Refutation85c.pure-applications.core-draft.lean'
core_path.write_text(core)

removals = [
    ('set_option maxHeartbeats 2000000\n', 'localize original numeric heartbeat limit per declaration'),
    ('set_option Elab.async false\n', 'remove development scheduling option'),
    ('set_option linter.unusedVariables false\n', 'remove development linter option'),
    ('attribute [local irreducible] AffineFrobeniusBrauerPresentation DecoratedBrauerMatchingSet\n'
     '  ComplexS3GroupAlgebraData\n', 'remove local irreducibility attributes; full re-elaboration required'),
]
policy = core
for old, _ in removals:
    assert policy.count(old) == 1
    policy = policy.replace(old, '', 1)
declaration = re.compile(r'^(?:(?:private|noncomputable) )*(?:theorem|def|abbrev|structure)\b', re.M)
starts = list(declaration.finditer(policy))
assert len(starts) == 15
insertions = []
for match in starts:
    position = match.start()
    before = policy[:position]
    if before.rstrip().endswith('-/'):
        comment_start = before.rfind('/--')
        if comment_start >= 0 and before[comment_start:].count('/-') == 1:
            position = comment_start
    insertions.append(position)
for position in reversed(insertions):
    policy = policy[:position] + 'set_option maxHeartbeats 2000000 in\n' + policy[position:]
marker = 'theorem RefutationOfThePrintedUniversalConjecture : ('
statement = lambda s: s.split(marker, 1)[1].split('\n) :=\n', 1)[0]
assert statement(raw) == statement(core) == statement(policy)
policy_path = HERE / 'Refutation85c.pure-applications.policy-draft.lean'
policy_path.write_text(policy)

scanner = ROOT / 'evidence/submission-policy/lint.py'
tree = ast.parse(scanner.read_text())
selected = [node for node in tree.body if
    (isinstance(node, ast.FunctionDef) and node.name == 'strip_comments') or
    (isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'BANNED' for t in node.targets))]
ns = {'re': re, 'errors': []}
exec(compile(ast.Module(body=selected, type_ignores=[]), str(scanner), 'exec'), ns)
code = ns['strip_comments'](policy)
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
record = {
    'status': 'prepared source only; checker4.33 kernel/Std3 verification PENDING',
    'native_credit_sha256': expected,
    'native_source_snapshot': str(snapshot.relative_to(ROOT)),
    'accepted_type_sha256': sha(state['translations'][endpoint]['type'].encode()),
    'core_source_sha256': sha(core_path.read_bytes()),
    'policy_source_sha256': sha(policy_path.read_bytes()),
    'policy_source_path': str(policy_path.relative_to(ROOT)),
    'semantic_blocks_replaced': changes,
    'private_helpers_retained_in_original_order': 14,
    'public_endpoint_statement_byte_identical': True,
    'removed_commands': [{'text': old, 'reason': reason} for old, reason in removals],
    'declaration_local_numeric_heartbeat_limits': len(insertions),
    'official_policy_pattern_scan_passed': True,
    'official_full_lint_claimed': False,
    'source_imports_are_development_support_only': True,
    'kernel_checked': False, 'compiler_launched': False,
    'native_state_or_canonical_source_changed': False,
    'final_site_source_emitted': False,
}
(HERE / 'pure-source-preparation.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({'core_sha256': record['core_source_sha256'], 'policy_sha256': record['policy_source_sha256'], 'status': record['status']}))
