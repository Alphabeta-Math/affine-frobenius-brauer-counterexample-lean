#!/usr/bin/env python3
"""Static support-only scan; not the final official submission lint."""
import ast
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
POLICY = ROOT / 'evidence/submission-policy/lint.py'
SOURCE = HERE / 'normalized/BrauerCounterexample/RightTokenClosure.lean'
# Reuse the exact snapshotted official comment stripper and banned-expression list,
# without executing the linter's submission-specific top-level code.
tree = ast.parse(POLICY.read_text())
select = [n for n in tree.body if (isinstance(n, ast.FunctionDef) and n.name == 'strip_comments')
          or (isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'BANNED' for t in n.targets))]
assert len(select) == 2
errors = []
ns = {'re': re, 'errors': errors}
exec(compile(ast.Module(body=select, type_ignores=[]), str(POLICY), 'exec'), ns)
source = SOURCE.read_text()
edits = json.loads((HERE / 'docs/edits.json').read_text())
code = ns['strip_comments'](source)
for pat in ns['BANNED']:
    match = re.search(pat, code)
    if match:
        errors.append('forbidden: ' + repr(match.group(0)))
for match in re.finditer(r'\bset_option\s+([\w.]+)\s+(\S+)(\s+in\b)?', code):
    name, val, has_in = match.group(1), match.group(2), match.group(3)
    if name not in ('maxHeartbeats', 'maxRecDepth', 'synthInstance.maxHeartbeats', 'synthInstance.maxSize') or not val.isdigit() or not has_in:
        errors.append('forbidden option: ' + match.group(0))
if '"' in code:
    errors.append('string literal')
if '✝' in code:
    errors.append('pretty-printer inaccessible hygiene identifier survived')
if re.search(r'(?<![\w])I(?![\w])|⊗ₛ|≫ₛ', code):
    errors.append('owned notation survived')
if re.search(r'\bOMA\.disproof\b', code):
    errors.append('unexpected terminal proof')
# Headers/values of the actual two public endpoints have no custom notation.
original_path = HERE.parent / 'algebra-port/BrauerCounterexample/RightTokenClosure.lean'
original = original_path.read_text()
raw = original_path.read_bytes()
cursor = 0
parts = []
for edit in edits['edits']:
    assert cursor <= edit['start'] <= edit['stop'] <= len(raw)
    parts += [raw[cursor:edit['start']], edit['text'].encode()]
    cursor = edit['stop']
parts.append(raw[cursor:])
if b''.join(parts) != SOURCE.read_bytes():
    errors.append('normalized source differs from exact recorded edit replay')
counts = dict(edits['counts'])
if code.count('without_expected_type') != counts['tensor']:
    errors.append('tensor without_expected_type wrapper count differs from actual macro expansions')
for marker in ['theorem RightTokenClosure_sourceRelations :', 'noncomputable def RightTokenClosure :']:
    tail_original = original[original.index(marker):]
    tail_normalized = source[source.index(marker):]
    # Numeric wrapper added before the later endpoint is allowed and not part of its value.
    tail_original = re.sub(r'^set_option maxHeartbeats 2000000 in\n', '', tail_original, flags=re.M)
    tail_normalized = re.sub(r'^set_option maxHeartbeats 2000000 in\n', '', tail_normalized, flags=re.M)
    if tail_original != tail_normalized:
        errors.append('public endpoint source changed after ' + marker)
result = {'ok': not errors, 'scope': 'support-only banned-syntax scan; imports/full terminal submission rules not tested',
          'source_sha256': hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
          'scanner_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
          'official_policy_sha256': hashlib.sha256(POLICY.read_bytes()).hexdigest(),
          'source_edit_replay_exact': 'normalized source differs from exact recorded edit replay' not in errors,
          'tensor_without_expected_type_count': code.count('without_expected_type'),
          'owned_macro_counts': counts, 'errors': errors, 'public_endpoint_type_and_value_source_unchanged': not any('public endpoint' in e for e in errors)}
(HERE / 'docs/static-scan.json').write_text(json.dumps(result, indent=2)+'\n')
print(json.dumps(result, indent=2))
raise SystemExit(bool(errors))
