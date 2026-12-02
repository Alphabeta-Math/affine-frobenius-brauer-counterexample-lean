#!/usr/bin/env python3
"""Freeze only engine-credited closure sources and prepare parser-only normalization input.
Never touches native state/files or emits a final disproof theorem.
"""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CHECKER = ROOT/'submission/checker'
SYNTAX = CHECKER/'syntax-normalization'
state = json.loads((ROOT/'state.json').read_text())
items = {i['id']: i for i in state['plan']['items']}
target = 'RefutationOfThePrintedUniversalConjecture'
order = []
def visit(n):
    if n in order: return
    for dep in items[n]['deps']: visit(dep)
    order.append(n)
visit(target)
assert len(order) == 13 and not {'RegularInductionGroupDotAndInverseBend', 'TokenClosureFactorsThroughCommutatorQuotient'} & set(order)
sha = lambda b: hashlib.sha256(b).hexdigest()
for d in ['snapshots', 'normalized', 'edits', 'drafts', 'logs', 'commands']:
    (HERE/d).mkdir(exist_ok=True)
rows = []
normalization = []
for name in order:
    native = ROOT/'BrauerCounterexample'/f'{name}.lean'
    credit = state.get('proved', {}).get(name)
    row = {'id': name, 'deps': items[name]['deps'], 'native_credit': credit,
           'accepted_type_sha256': sha(state['translations'][name]['type'].encode()),
           'available': False}
    if not credit or not native.exists():
        row['status'] = 'native source not yet engine-verified; no stub emitted'
        rows.append(row); continue
    raw = native.read_bytes()
    assert sha(raw) == credit, ('native source/credit mismatch', name)
    row.update(native_path=str(native.relative_to(ROOT)), native_sha256=credit, available=True)
    if name == 'SymmetricInvolutiveFrobeniusData':
        row['status'] = 'reused public transparent alias; no duplicate native body'
        rows.append(row); continue
    choices = [CHECKER/'algebra-port/BrauerCounterexample'/f'{name}.lean']
    if name == 'DecoratedBrauerMatchingSet':
        choices.insert(0, CHECKER/'decorated-set-port/BrauerCounterexample'/f'{name}.lean')
    source = next((p for p in choices if p.exists()), native)
    content = source.read_bytes()
    row['selected_source_path'] = str(source.relative_to(ROOT))
    row['selected_source_sha256'] = sha(content)
    row['source_origin'] = 'checker compatibility source' if source != native else 'verified native source; combined4.33 API replay remains obligatory'
    if name == 'AffineFrobeniusBrauerPresentation':
        marker = b'noncomputable def AffineFrobeniusBrauerPresentation : ('
        assert content.count(marker) == 1
        content = content.split(marker)[0]
        assert content.rstrip().endswith(b'end AffineFrobeniusBrauerPresentation')
        row['body_selection'] = 'complete helper namespace only; root quotient endpoint reused via public transparent alias'
    if name == 'RightTokenClosure':
        row['normalized_path'] = str((SYNTAX/'normalized/BrauerCounterexample/RightTokenClosure.lean').relative_to(ROOT))
        row['status'] = 'strict three-macro syntax-normalizer owns output; exact source check/audit remains obligatory'
        rows.append(row); continue
    digest = sha(content)
    snap = HERE/'snapshots'/f'{name}.{digest}.lean'
    if snap.exists(): assert snap.read_bytes() == content
    else: snap.write_bytes(content)
    out = HERE/'normalized'/f'{name}.{digest}.lean'
    edits = HERE/'edits'/f'{name}.{digest}.json'
    row.update(snapshot_path=str(snap.relative_to(ROOT)), snapshot_sha256=digest,
               normalized_path=str(out.relative_to(ROOT)), edits_path=str(edits.relative_to(ROOT)),
               status='prepared parser-only input; no4.33 proof credit')
    normalization.append((snap, out, edits))
    rows.append(row)
lines = ['import tool.Normalize']
for src, out, edits in normalization:
    # JSON string literals are emitted into a Lean source file, never interpolated into shell code.
    lines.append(f'#normalize_support {json.dumps(str(src))} to {json.dumps(str(out))} edits {json.dumps(str(edits))}')
batch = SYNTAX/'tool/RunSupport.lean'
batch.write_text('\n'.join(lines)+'\n')
manifest = {'status': 'source integration preparation; not a completed proof or native credit',
            'dependency_order': order, 'modules': rows,
            'missing_native_endpoints': [r['id'] for r in rows if not r['available']],
            'native_refutation_verified': next(r['available'] for r in rows if r['id']==target),
            'normalizer_batch_path': str(batch.relative_to(ROOT)), 'normalizer_batch_sha256': sha(batch.read_bytes()),
            'public_statement_source_sha256': sha((CHECKER/'prototype/full-scope/statements/arxiv-2403.09103.lean').read_bytes()),
            'public_development_artifact': {'path': 'submission/checker/prototype/full-scope/Statement.olean',
              'sha256': sha((CHECKER/'prototype/full-scope/Statement.olean').read_bytes()),
              'canonical_OMAStatements_artifact_claimed': False},
            'checker_receipt_bindings': {
                str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in [
                    CHECKER/'algebra-port/receipt.json',
                    CHECKER/'algebra-port/presentation-receipt.json',
                    CHECKER/'algebra-port/right-token-closure-source-check-receipt.json',
                    CHECKER/'decorated-set-port/receipt.json',
                    CHECKER/'prototype/full-scope/receipt.json',
                ] if p.exists()},
            'native_state_or_sources_changed': False, 'final_disproof_generated': False}
(HERE/'inputs-manifest.json').write_text(json.dumps(manifest, indent=2)+'\n')
print('Prepared',len(normalization),'parser-only module inputs; missing:', ', '.join(manifest['missing_native_endpoints']))
