#!/usr/bin/env python3
"""After re-registration, bind import/comment-only changes to frozen proof code.

This records evidence only; it never changes native state, rewrites a frozen
checker candidate, or claims a checker-version proof pass.
"""
from pathlib import Path
import ast
import difflib
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sha = lambda b: hashlib.sha256(b).hexdigest()
state = json.loads((ROOT / 'state.json').read_text())
current_credit_bindings = []
for name, credit in state.get('proved', {}).items():
    path = ROOT / 'BrauerCounterexample' / (name + '.lean')
    assert path.exists() and sha(path.read_bytes()) == credit, (name, 'current native source/credit mismatch')
    current_credit_bindings.append({'endpoint': name, 'current_native_source_sha256': credit})
assert len(current_credit_bindings) == 15, 'all fifteen native credits must be present before rebinding'
prepared = json.loads((HERE / 'closed-support-source-receipt.json').read_text())
prepared_rows = {row['id']: row for row in prepared['modules']}
frozen = {
    'DecoratedThroughStringWithZeroBubble': HERE / 'unverified-through/79b700d31bae104f8a40e43c89084bbd7ef9e5c9ef1da43b1abed997251cc805.lean',
    'RefutationOfThePrintedUniversalConjecture': HERE / 'refutation-pure/85c31e871b569d22ccc00bfaf5e8b72f3736452c159bfd5b8a18f6b96776d6a0.lean',
}
without_imports = lambda s: re.sub(r'^import \S+\s*\n', '', s, flags=re.M)
imports = lambda s: re.findall(r'^import (\S+)\s*$', s, re.M)
scanner = ROOT / 'evidence/submission-policy/lint.py'
tree = ast.parse(scanner.read_text())
nodes = [node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == 'strip_comments']
ns = {'errors': []}
exec(compile(ast.Module(body=nodes, type_ignores=[]), str(scanner), 'exec'), ns)
def noncomment_code_lines(text):
    # Keep every nonblank code line byte-for-byte, including indentation and
    # string/quoted-identifier contents. Only comment-only/blank lines vanish.
    stripped = ns['strip_comments'](without_imports(text))
    assert not ns['errors'], ns['errors']
    return '\n'.join(line for line in stripped.splitlines() if line.strip())

rows = []
for name, before_path in frozen.items():
    current = ROOT / 'BrauerCounterexample' / (name + '.lean')
    native_credit = state.get('proved', {}).get(name)
    assert native_credit, (name, 'native re-registration remains pending')
    assert native_credit == sha(current.read_bytes())
    before = before_path.read_text()
    after = current.read_text()
    assert sha(before_path.read_bytes()) == prepared_rows[name]['native_credit_sha256']
    strict_import_only = without_imports(before) == without_imports(after)
    assert noncomment_code_lines(before) == noncomment_code_lines(after), (name, 'proof code changed; import/comment-only rebinding is invalid')
    marker = 'theorem ' + name + ' : ('
    endpoint_statement = lambda text: text.split(marker, 1)[1].split('\n) :=\n', 1)[0]
    assert endpoint_statement(before) == endpoint_statement(after)
    assert sha(state['translations'][name]['type'].encode()) == prepared_rows[name]['accepted_type_sha256']
    added = [module for module in imports(after) if module not in imports(before)]
    removed = [module for module in imports(before) if module not in imports(after)]
    assert all(module.startswith('BrauerCounterexample.') and
        module.rsplit('.', 1)[1] in prepared['dependency_order'] for module in added)
    diff_path = HERE / (name + '.native-import-and-comment-registration.diff')
    diff_path.write_text(''.join(difflib.unified_diff(before.splitlines(keepends=True),
        after.splitlines(keepends=True), fromfile=str(before_path.relative_to(ROOT)),
        tofile=str(current.relative_to(ROOT)))))
    snapshot = HERE / 'registration-snapshots' / (name + '.' + native_credit + '.lean')
    snapshot.parent.mkdir(exist_ok=True)
    if snapshot.exists():
        assert snapshot.read_bytes() == current.read_bytes()
    else:
        snapshot.write_bytes(current.read_bytes())
    rows.append({'endpoint': name, 'earlier_verified_source_sha256': sha(before_path.read_bytes()),
        'new_registered_source_sha256': native_credit,
        'strict_raw_body_identity_except_imports': strict_import_only,
        'proof_code_except_comments_and_imports_byte_identical': True,
        'noncomment_code_lines_sha256': sha(noncomment_code_lines(before).encode()),
        'public_endpoint_statement_byte_identical': True,
        'comment_only_changes_beyond_imports': not strict_import_only,
        'new_registered_source_snapshot': str(snapshot.relative_to(ROOT)),
        'accepted_type_sha256': prepared_rows[name]['accepted_type_sha256'],
        'imports_added': added, 'imports_removed': removed,
        'diff_path': str(diff_path.relative_to(ROOT)), 'diff_sha256': sha(diff_path.read_bytes())})
record = {'status': 'native import-and-comment-only re-registration bound to frozen exact proof code',
    'all_current_native_credited_sources_match': current_credit_bindings,
    'native_graph_acceptance_claimed': False,
    'initial_strict_import_only_attempt': 'stopped before receipt because explanatory comments also changed',
    'comparison': 'official comment lexer, remove imports and blank/comment-only lines; retain all other code lines exactly',
    'comment_lexer_path': str(scanner.relative_to(ROOT)), 'comment_lexer_sha256': sha(scanner.read_bytes()),
    'endpoints': rows, 'frozen_checker_sources_rewritten': False,
    'checker_version_pass_claimed': False, 'native_state_or_sources_changed': False,
    'closed_support_outputs': prepared['outputs']}
(HERE / 'native-import-and-comment-registration-rebinding.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(record, indent=2))
