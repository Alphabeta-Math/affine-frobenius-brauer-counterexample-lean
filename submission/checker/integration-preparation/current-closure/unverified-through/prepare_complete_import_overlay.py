#!/usr/bin/env python3
"""Put every checked supplier in one complete Lean package-prefix directory."""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CHECKER = ROOT / 'submission/checker'
sha = lambda b: hashlib.sha256(b).hexdigest()
overlay = HERE / 'checker-4.33-imports'
package = overlay / 'BrauerCounterexample'
package.mkdir(parents=True, exist_ok=True)
suppliers = sorted((CHECKER / 'algebra-port/out/BrauerCounterexample').glob('*.olean'))
suppliers += [CHECKER / 'decorated-set-port/out/BrauerCounterexample/DecoratedBrauerMatchingSet.olean']
assert len(suppliers) == 8, len(suppliers)
rows = []
for source in suppliers:
    target = source.resolve()
    assert target.is_relative_to(CHECKER)
    link = package / source.name
    if link.is_symlink():
        assert link.resolve() == target
    else:
        assert not link.exists()
        link.symlink_to(target)
    rows.append({'module': 'BrauerCounterexample.' + source.stem,
                 'link_path': str(link.relative_to(ROOT)),
                 'supplier_path': str(target.relative_to(ROOT)),
                 'sha256': sha(target.read_bytes())})
assert next(r['sha256'] for r in rows if r['module'].endswith('.DecoratedBrauerMatchingSet')) == 'e17bbb3d05d66e163a2a210ba2a3d15cd604aba4f486d31c99202c29438b729c'
base = (CHECKER / 'algebra-port/docs/provenance/lean-path.txt').read_text().strip()
lean_path = str(overlay) + ':' + base
path = HERE / 'combined-no-optional-guards-complete-lean-path.txt'
path.write_text(lean_path + '\n')
record = {'status': 'complete checked4.33 supplier symlink package prepared; no compiler launched',
          'reason': 'Lean resolves a module package prefix from one directory; per-file fallback is insufficient',
          'lean_path_file': str(path.relative_to(ROOT)), 'suppliers': rows,
          'supplier_artifact_bytes_changed': False, 'native_artifacts_included': False,
          'combined_source_sha256': sha((HERE / 'CombinedRightCyclicPureThrough.NoOptionalGuards.lean').read_bytes())}
(HERE / 'complete-import-overlay-receipt.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({'suppliers': len(rows), 'lean_path_file': str(path.relative_to(ROOT))}))
