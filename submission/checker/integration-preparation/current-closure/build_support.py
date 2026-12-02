#!/usr/bin/env python3
"""Deterministic, fail-closed source flattening. Never emits OMA.disproof."""
from pathlib import Path
import ast
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SYNTAX = ROOT/'submission/checker/syntax-normalization'
sha = lambda b: hashlib.sha256(b).hexdigest()
manifest = json.loads((HERE/'inputs-manifest.json').read_text())
assert manifest['public_statement_source_sha256'] == '6309d09d9a9a5debb143dd95c951a7d1e5540c388df820ede897a87211fdf74e'
policy = ROOT/'evidence/submission-policy/lint.py'
tree = ast.parse(policy.read_text())
selected = [n for n in tree.body if (isinstance(n, ast.FunctionDef) and n.name == 'strip_comments') or
            (isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'BANNED' for t in n.targets))]
ns = {'re': re, 'errors': []}
exec(compile(ast.Module(body=selected, type_ignores=[]), str(policy), 'exec'), ns)
modules = []
bodies = []
for row in manifest['modules']:
    if not row['available'] or row['id'] == 'SymmetricInvolutiveFrobeniusData': continue
    name = row['id']; path = ROOT/row['normalized_path']
    if not path.exists(): raise SystemExit('BLOCKED: parser-normalized source missing for '+name)
    body = path.read_text()
    if name == 'RightTokenClosure':
        scan = json.loads((SYNTAX/'docs/static-scan.json').read_text())
        assert scan['ok'] and scan['source_sha256'] == sha(path.read_bytes()), 'Right static scan is stale/failed'
        assert scan.get('scanner_sha256') == sha((SYNTAX/'check_source.py').read_bytes())
    else:
        raw = (ROOT/row['snapshot_path']).read_bytes()
        assert sha(raw) == row['snapshot_sha256']
        edits = json.loads((ROOT/row['edits_path']).read_text())
        assert not edits['counts'], 'Unexpected owned-macro transformation in support module'
        parts=[]; cursor=0
        for e in edits['edits']:
            assert cursor <= e['start'] <= e['stop'] <= len(raw)
            parts += [raw[cursor:e['start']], e['text'].encode()]; cursor=e['stop']
        parts.append(raw[cursor:])
        assert b''.join(parts) == path.read_bytes(), ('edit replay mismatch',name)
    imports = re.findall(r'^import (\S+)\s*$', body, re.M)
    for imp in imports:
        assert imp == 'Mathlib' or imp.startswith('Mathlib.') or (imp.startswith('BrauerCounterexample.') and imp.rsplit('.',1)[-1] in manifest['dependency_order']), imp
    body = re.sub(r'^import \S+\s*\n', '', body, flags=re.M)
    bodies.append('/- Verified native endpoint support: '+name+'; normalized source SHA256 '+sha(path.read_bytes())+' -/\n'+body)
    modules.append({'id':name,'normalized_path':row['normalized_path'],'normalized_source_sha256':sha(path.read_bytes()),'original_imports':imports})
aliases = '''/- Transparent reuse of the exact public unspecialized data and source quotient.
No imported statement proof or conjecture conclusion is used. -/
noncomputable abbrev SymmetricInvolutiveFrobeniusData :=
  @OMA.S_arxiv_2403_09103.SymmetricInvolutiveFrobeniusData

noncomputable abbrev AffineFrobeniusBrauerPresentation :=
  @OMA.S_arxiv_2403_09103.AffineFrobeniusBrauerPresentation

'''
body = '/- SUPPORT DRAFT ONLY. No terminal OMA.disproof is generated. -/\n\n'+aliases+'\n'.join(bodies)
code = ns['strip_comments'](body)
errors = list(ns['errors'])
for pat in ns['BANNED']:
    if m := re.search(pat,code): errors.append('forbidden: '+repr(m.group(0)))
for m in re.finditer(r'\bset_option\s+([\w.]+)\s+(\S+)(\s+in\b)?',code):
    name,val,inside=m.group(1),m.group(2),m.group(3)
    if name not in ('maxHeartbeats','maxRecDepth','synthInstance.maxHeartbeats','synthInstance.maxSize') or not val.isdigit() or not inside:
        errors.append('forbidden option: '+m.group(0))
assert not errors, errors
assert not re.search(r'\b(?:MackeyDiagrams|RegularInductionGroupDotAndInverseBend|TokenClosureFactorsThroughCommutatorQuotient|OMA\.disproof)\b',code)
assert '✝' not in code and '⊗ₛ' not in code and '≫ₛ' not in code
stem = 'Support.full' if not manifest['missing_native_endpoints'] else 'Support.available'
outputs = {}
for mode, first_import in [('development','Statement'),('canonical','OMAStatements.S_arxiv_2403_09103')]:
    text = 'import '+first_import+'\nimport Mathlib\n\n'+body
    assert len(text.encode()) <= 512*1024
    path = HERE/'drafts'/f'{stem}.{mode}.lean'; path.write_text(text)
    outputs[str(path.relative_to(ROOT))] = {'sha256':sha(text.encode()),'bytes':len(text.encode()),'kernel_checked':False}
record = {'status':'deterministic source draft only; combined kernel/axiom check remains obligatory',
          'input_manifest_sha256':sha((HERE/'inputs-manifest.json').read_bytes()),
          'modules':modules,'missing_native_endpoints':manifest['missing_native_endpoints'],
          'public_Frob_and_P_reused_via_transparent_aliases':True,'complete_P_helper_namespace_retained':True,
          'duplicate_P_quotient_body_emitted':False,'owner_regular_endpoint_emitted':False,
          'canonical_artifact_relabelled_or_claimed':False,'final_disproof_generated':False,
          'static_banned_syntax_scan_ok':True,'official_lint_claimed':False,'outputs':outputs}
(HERE/'support-source-receipt.json').write_text(json.dumps(record,indent=2)+'\n')
print('Draft source emitted, no final theorem; missing:', ', '.join(manifest['missing_native_endpoints']))
