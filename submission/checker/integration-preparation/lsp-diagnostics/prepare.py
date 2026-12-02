#!/usr/bin/env python3
"""Freeze the pinned LSP diagnostic input and protected prefix; no Lean process."""
from pathlib import Path
import hashlib
import json
from lsp_core import utf16_position

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CHECKER = ROOT / 'submission/checker'
THROUGH = HERE.parent / 'current-closure/unverified-through'
TOOLCHAIN = Path('/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.33.1')
sha = lambda b: hashlib.sha256(b).hexdigest()
source = THROUGH / 'CombinedRightCyclicPureThrough.DeclarationDiagnostic.lean'
assert sha(source.read_bytes()) == '75d34f3ed203b18f446cd7e4a87e9979c4452a33518a22fd9c8a1260602bf7f6'
prefix = CHECKER / 'algebra-port/development/NormalizedRightCyclicResultImmediateAXNoGuardsPrefix.lean'
assert sha(prefix.read_bytes()) == '4e48ef45a5ebf11685d99b2c1df66f1d95bac51fe80c4e90c9ea8b26f9d0a0e2'
protected = 'import BrauerCounterexample.DecoratedBrauerMatchingSet\n' + prefix.read_text()
assert source.read_text().startswith(protected)
assert '\r' not in source.read_text()
initial = HERE / 'InitialDiagnostic.lean'
initial.write_bytes(source.read_bytes())
protected_path = HERE / 'ProtectedPrefix.lean'
protected_path.write_text(protected)
overlay = json.loads((THROUGH / 'complete-import-overlay-receipt.json').read_text())
for row in overlay['suppliers']:
    assert sha((ROOT / row['link_path']).read_bytes()) == row['sha256']
protocol = [
    ('Lean/Server/Utils.lean', '197: non-file URI maps to externalUriToName'),
    ('Lean/Server/Watchdog.lean', '840: URI passed directly to --worker; 1230: didOpen accepts URI'),
    ('Lean/Server/FileWorker/SetupFile.lean', '84: non-file URI returns noLakefile before invoking Lake'),
    ('Lean/Server/FileWorker.lean', '424: noLakefile uses header imports; 1044: worker maps external URI'),
    ('Lean/Data/Lsp/Extra.lean', '44: waitForDiagnostics version barrier; 95: versioned fileProgress'),
    ('Lean/Elab/Tactic/ElabTerm.lean', '311: built-in with_reducible implementation'),
    ('Lean/Meta/Basic.lean', '1281: reducible transparency unfolds only reducible definitions'),
]
manifest = {
    'status': 'source-only prepared route; NO server/compiler launched',
    'initial_document_path': str(initial.relative_to(ROOT)),
    'initial_document_sha256': sha(initial.read_bytes()),
    'protected_prefix_path': str(protected_path.relative_to(ROOT)),
    'protected_prefix_sha256': sha(protected_path.read_bytes()),
    'protected_prefix_codepoints': len(protected),
    'protected_prefix_utf8_bytes': len(protected.encode()),
    'protected_prefix_end_UTF16': utf16_position(source.read_text(), len(protected)),
    'prefix_source_sha256': sha(prefix.read_bytes()),
    'lean_binary': str(TOOLCHAIN / 'bin/lean'),
    'lean_toolchain': 'leanprover/lean4:v4.33.1',
    'mathlib_revision': '0df444a360eaa60ab8c11dca51a86af692955474',
    'lean_path': (THROUGH / 'combined-no-optional-guards-complete-lean-path.txt').read_text().strip(),
    'suppliers': overlay['suppliers'],
    'document_uri': 'untitled:BrauerPinned433Diagnostic.lean',
    'dependencyBuildMode': 'never',
    'untitled_URI_supported_by_pinned_server_source': True,
    'source_references': [{'path': str(TOOLCHAIN / 'src/lean' / name),
        'sha256': sha((TOOLCHAIN / 'src/lean' / name).read_bytes()), 'locator': locator}
        for name, locator in protocol],
    'didChange_requires_range_after_protected_prefix': True,
    'full_document_replacement_forbidden': True,
    'one_document_worker_only': True,
    'fresh_final_official_CLI_kernel_check_still_mandatory': True,
}
(HERE / 'preparation.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(json.dumps({'status': manifest['status'], 'initial_sha256': manifest['initial_document_sha256'],
                  'protected_prefix_end_UTF16': manifest['protected_prefix_end_UTF16']}))
