#!/usr/bin/env python3
"""Assemble pinned closed-source drafts and scan source only. Never runs Lean."""
from pathlib import Path
import ast
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CLOSURE = ROOT / 'submission/checker/integration-preparation/current-closure'
sha = lambda b: hashlib.sha256(b).hexdigest()
EXPECTED = {
    'canonical': 'd5a9ecd24839b9268c4de54e02ab11d3247e4848e3ed0ec231699c55339a749c',
    'development': '14af49f39728adc834af67b5bfc92426e44a64714e8c26bddc13c7929619cd27',
}
FRAGMENT_SHA = 'ad582d45e64e5504f02392102850f88b60d0de0ea901551d81d71dd188c57856'
fragment_path = HERE / 'FinalBridge.fragment.lean'
fragment = fragment_path.read_bytes()
assert sha(fragment) == FRAGMENT_SHA
support_receipt_path = CLOSURE / 'closed-support-source-receipt.json'
support_receipt = json.loads(support_receipt_path.read_text())
state = json.loads((ROOT / 'state.json').read_text())
name = 'RefutationOfThePrintedUniversalConjecture'
endpoint = state['translations'][name]['type']
assert sha(endpoint.encode()) == '57280967120b487781b451e69ecf3013eab4f2e7bf919f45d281d7dee33a7c3d'
public = ROOT / 'submission/checker/prototype/full-scope/statements/arxiv-2403.09103.lean'
assert sha(public.read_bytes()) == '6309d09d9a9a5debb143dd95c951a7d1e5540c388df820ede897a87211fdf74e'
policy = ROOT / 'evidence/submission-policy/lint.py'
tree = ast.parse(policy.read_text())
nodes = [node for node in tree.body if
    (isinstance(node, ast.FunctionDef) and node.name == 'strip_comments') or
    (isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'BANNED' for t in node.targets))]
ns = {'re': re, 'errors': []}
exec(compile(ast.Module(body=nodes, type_ignores=[]), str(policy), 'exec'), ns)
outputs = {}
for mode, expected in EXPECTED.items():
    support_path = CLOSURE / 'drafts' / ('Support.closed.' + mode + '.lean')
    support = support_path.read_bytes()
    assert sha(support) == expected
    assert support_receipt['outputs'][str(support_path.relative_to(ROOT))]['sha256'] == expected
    text = (support + b'\n' + fragment).decode()
    assert ('theorem ' + name + ' : (\n' + endpoint + '\n) :=') in text
    code = ns['strip_comments'](text)
    errors = list(ns['errors'])
    for pattern in ns['BANNED']:
        if match := re.search(pattern, code):
            errors.append('forbidden: ' + repr(match.group(0)))
    for match in re.finditer(r'\bset_option\s+([\w.]+)\s+(\S+)(\s+in\b)?', code):
        if match[1] not in ('maxHeartbeats', 'maxRecDepth', 'synthInstance.maxHeartbeats', 'synthInstance.maxSize') or not match[2].isdigit() or not match[3]:
            errors.append('forbidden option: ' + match.group(0))
    imports = re.findall(r'^import (\S+)\s*$', code, re.M)
    assert imports == [('OMAStatements.S_arxiv_2403_09103' if mode == 'canonical' else 'Statement'), 'Mathlib']
    assert code.count('OMA.disproof') == 1
    assert 'theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_09103.main) :=' in code
    main = 'OMA.S_arxiv_2403_09103.main'
    assert main not in re.sub(r'type_of%\s*@' + re.escape(main), '', code)
    assert not re.search(r'\b(?:MackeyDiagrams|RegularInductionGroupDotAndInverseBend|TokenClosureFactorsThroughCommutatorQuotient|AdmissibleUndottedBubbleVanishes)\b', code)
    assert not errors, errors
    assert len(text.encode()) < 512 * 1024
    path = HERE / ('Final.closed.' + mode + '.draft.lean')
    path.write_text(text)
    outputs[str(path.relative_to(ROOT))] = {
        'sha256': sha(path.read_bytes()), 'bytes': path.stat().st_size,
        'support_input': str(support_path.relative_to(ROOT)), 'support_sha256': expected,
        'imports': imports, 'fragment_suffix_byte_exact': path.read_bytes().endswith(fragment),
        'static_policy_pattern_scan_pass': True, 'main_only_under_type_of': True,
        'exact_accepted_refutation_type_retained': True,
        'kernel_checked': False, 'recursive_axioms_checked': False,
    }
record = {
    'status': 'complete closed-source drafts with exact OMA terminal wrapper; kernel and standard-three audit PENDING',
    'support_source_receipt': {'path': str(support_receipt_path.relative_to(ROOT)), 'sha256': sha(support_receipt_path.read_bytes())},
    'fragment': {'path': str(fragment_path.relative_to(ROOT)), 'sha256': FRAGMENT_SHA},
    'scanner_policy_sha256': sha(policy.read_bytes()),
    'source_closure_endpoint_count': len(support_receipt['dependency_order']),
    'native_source_hashes_are_historical_receipt_bindings': True,
    'current_native_credit_or_graph_completion_claimed': False,
    'native_import_dependency_rebinding_and_final_graph_owned_by_root': True,
    'canonical_module_staging': 'realcheck.sh must build canonical source; never rename Statement.olean',
    'compiler_or_replay_jobs_launched': False,
    'official_lint_or_checker_pass_claimed': False,
    'outputs': outputs,
}
(HERE / 'closed-source-draft-receipt.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({'outputs': outputs, 'status': record['status']}, indent=2))
