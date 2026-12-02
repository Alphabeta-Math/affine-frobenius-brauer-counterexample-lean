#!/usr/bin/env python3
"""Standalone, fail-closed native readiness and final replay receipts.

No command imports or launches the workflow engine. `preflight` is read-only.
Build/audit/archive commands require a frozen, fully verified native snapshot.
"""
import argparse
from datetime import datetime, timezone
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BUILD = Path('.lake/build/lib/lean')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
OWNER_REV = 'e365e037251b6961dd46aad7dd37066d28745dcf'
OWNER_SEEDS = ['MackeyDiagrams.DotLabels', 'MackeyDiagrams.AlgebraDot', 'Proofs.CupCapDotSlides']
OWNER_NAMES = ['MackeyDiagrams.DotLabel.upDrawing_basis',
               'MackeyDiagrams.DotLabel.downDrawing_basis',
               'MackeyDiagrams.AlgebraUpDot.eval_apply', 'MackeyDiagrams.Dot.inverse',
               'CupCapDotSlides']
CONFIGS = ['lean-toolchain', 'lake-manifest.json', 'lakefile.toml', 'lakefile.lean']
SUFFIXES = ['.olean', '.olean.hash', '.olean.private', '.olean.private.hash',
            '.olean.server', '.olean.server.hash', '.ilean', '.ilean.hash',
            '.ir', '.ir.hash', '.ir.sig', '.ir.sig.hash', '.trace']


def sha(path):
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(block)
    return digest.hexdigest()


def load(path):
    return json.loads(path.read_text())


def dump(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


def inside(name):
    path = Path(name)
    if path.is_absolute() or '..' in path.parts:
        raise ValueError('Expected a project-relative path: ' + str(name))
    resolved = (ROOT / path).resolve()
    if not resolved.is_relative_to(ROOT):
        raise ValueError('Path escapes the project: ' + str(name))
    return ROOT / path


def hashes(paths):
    return {str(p.relative_to(ROOT)): sha(p) for p in sorted(set(paths))}


def verify_hashes(records):
    for name, digest in records.items():
        if sha(inside(name)) != digest:
            raise ValueError('Changed or missing bound file: ' + name)


def js_json(value):
    """JSON.stringify-compatible encoding for this native JSON protocol.

    Undefined array entries are supplied as None by graph_hash. Object order is
    significant; JavaScript's integer-index property ordering is reproduced.
    Reject floats/unsafe integers rather than guess a different JS encoding.
    """
    if isinstance(value, float) or (type(value) is int and abs(value) > 2**53 - 1):
        raise ValueError('Unsupported number in native graph binding')
    if isinstance(value, dict):
        numeric = sorted((k for k in value if re.fullmatch(r'0|[1-9][0-9]*', k)
                          and int(k) < 2**32 - 1), key=int)
        value = {k: json.loads(js_json(value[k]))
                 for k in numeric + [k for k in value if k not in numeric]}
    elif isinstance(value, list):
        value = [json.loads(js_json(x)) for x in value]
    return json.dumps(value, ensure_ascii=False, separators=(',', ':'), allow_nan=False)


def graph_hash(state):
    # Mirrors workflow-engines/tools/lean-workflow/coordination.mts,
    # proofGraphInput(includeProofs=true), without importing that engine.
    inp = state['input']
    if inp.get('proofWorkspaces'):
        raise ValueError('Alternate native proof workspaces need an explicit replay adapter')
    statements = state.get('proofStatements', {})
    items = [[i['id'], i['kind'], i['deps'], (state['translations'].get(i['id'])
              if state['translations'].get(i['id']) is not None else statements.get(i['id'])),
              state['proved'].get(i['id'])] for i in state['plan']['items']]
    external_file = ROOT / 'evidence/external-lean-verifications.json'
    external = load(external_file) if external_file.exists() else {}
    # Planned identifiers use ASCII UpperCamelCase. Locale-sensitive mixed-case
    # ties in future blocker keys are rejected instead of silently reordering.
    def entries(key):
        values = state.get(key) or {}
        if any(not re.fullmatch(r'[A-Z][A-Za-z0-9_]*', k) for k in values) or len({k.lower() for k in values}) != len(values):
            raise ValueError('Ambiguous native locale ordering in ' + key)
        return [[k, values[k]] for k in sorted(values, key=lambda k: k.lower())]
    value = [inp['lean'], inp['mathlib'], inp.get('imports'), inp.get('moduleRoot'),
             items, entries('proofBlockers'), entries('proofExternalHolds')]
    if external:
        value.append(external)
    if inp.get('proofWorkspaces') is not None:
        value.append(inp['proofWorkspaces'])
    if inp.get('itemImports') is not None:
        value.append(inp['itemImports'])
    return hashlib.sha256(js_json(value).encode()).hexdigest()


def accepted_axioms(output, name):
    if re.search(r'\bsorryAx\b|\berror:', output, re.I):
        return False
    if "'" + name + "' does not depend on any axioms" in output:
        return True
    match = re.search("'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", output)
    return bool(match) and {a.strip() for a in match[1].split(',') if a.strip()} <= ALLOWED


def owner_manifest(state):
    meta = load(ROOT / 'evidence/owner-reuse/manifest.json')
    if (meta['repository'] != 'https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean' or
            meta['revision'] != OWNER_REV or meta['seeds'] != OWNER_SEEDS or
            meta['module_count'] != 64 or len(meta['modules']) != 64 or
            meta['lean'] != state['input']['lean'] or meta['mathlib'] != state['input']['mathlib']):
        raise ValueError('Owner pin or exact 64-module manifest changed')
    modules = {x['module']: x for x in meta['modules']}
    if len(modules) != 64:
        raise ValueError('Duplicate owner modules')
    seen = set()
    def visit(name):
        if name in seen:
            return
        seen.add(name)
        source = inside(modules[name]['source'])
        if not source.is_relative_to(ROOT / 'vendor/mackey-core') or sha(source) != modules[name]['source_sha256']:
            raise ValueError('Owner source pin mismatch: ' + name)
        for line in source.read_text().splitlines():
            match = re.match(r'\s*(?:public\s+)?import\s+(.+)', line)
            for dep in match[1].split() if match else []:
                if dep in modules:
                    visit(dep)
                elif dep.startswith(('MackeyDiagrams', 'Proofs.')):
                    raise ValueError('Owner import outside the manifest: ' + dep)
    for seed in OWNER_SEEDS:
        visit(seed)
    if seen != set(modules):
        raise ValueError('Owner seed closure is not exactly the recorded 64 modules')
    return meta


def inspect_native(check_artifacts=True):
    state = load(ROOT / 'state.json')
    items = state['plan']['items']
    ids = [i['id'] for i in items]
    if not ids or len(set(ids)) != len(ids) or any(not re.fullmatch(r'[A-Z][A-Za-z0-9_]*', n) for n in ids):
        raise ValueError('Invalid current plan identifiers')
    module = state['input'].get('moduleRoot', 'Proofs')
    if not re.fullmatch(r'[A-Z][A-Za-z0-9_]*', module):
        raise ValueError('Invalid module root')
    issues, endpoints = [], {}
    pins = load(ROOT / 'lake-manifest.json')
    if ((ROOT / 'lean-toolchain').read_text().strip() != state['input']['lean'] or
            not any(x.get('name') == 'mathlib' and x.get('rev') == state['input']['mathlib'] for x in pins['packages'])):
        issues.append('Project toolchain/mathlib pins differ from native input')
    owner = owner_manifest(state)
    for item in items:
        n = item['id']
        problems = []
        source = ROOT / module / (n + '.lean')
        artifact = ROOT / BUILD / module / (n + '.olean')
        receipt_file = ROOT / 'evidence' / (n + '-compile.json')
        if n not in state['proved']:
            problems.append('no native proof credit')
        try:
            digest, receipt = sha(source), load(receipt_file)
            if digest != state['proved'].get(n) or digest != receipt.get('source_sha256'):
                problems.append('source/proved/receipt binding mismatch')
            if receipt.get('ok') is not True or receipt.get('build', {}).get('code') != 0:
                problems.append('no successful native compile receipt')
            ax = receipt.get('axioms', {})
            if ax.get('code') != 0 or not accepted_axioms(ax.get('output', ''), n):
                problems.append('no matching recursive standard-three axiom evidence')
            if check_artifacts and sha(artifact) != receipt.get('olean_sha256'):
                problems.append('native artifact/receipt binding mismatch')
            translation = ROOT / 'translations' / (n + '.json')
            if load(translation) != state['translations'].get(n):
                problems.append('accepted translation file/state mismatch')
            endpoints[n] = {'source': str(source.relative_to(ROOT)), 'source_sha256': digest,
                            'receipt': str(receipt_file.relative_to(ROOT)), 'receipt_sha256': sha(receipt_file),
                            'native_olean_sha256': receipt.get('olean_sha256')}
        except (OSError, ValueError, KeyError) as error:
            problems.append('missing/unreadable source, artifact or evidence: ' + str(error))
        if problems:
            issues.append(n + ': ' + '; '.join(problems))
    graph = state.get('proofGraph', {})
    current_hash = graph_hash(state)
    if not graph.get('verified'):
        issues.append('Native proofGraph is not verified')
    if graph.get('inputHash') != current_hash:
        issues.append('Native proofGraph inputHash does not match current bindings')
    body = graph.get('graph', {})
    routes = body.get('routes', [])
    if len(routes) != len(ids) or {r.get('id') for r in routes} != set(ids):
        issues.append('Native proofGraph does not cover the exact current plan')
    plan = {i['id']: i for i in items}
    for route in routes:
        n = route.get('id')
        if graph.get('verified') and (n not in plan or route.get('proofHash') != state['proved'].get(n) or
                not state['proved'].get(n) or not set(route.get('deps', [])) <= set(plan[n]['deps'])):
            issues.append('Native proofGraph compiled-proof/dependency binding missing or stale: ' + str(n))
    if body.get('repairs') or body.get('holds') or body.get('blocker'):
        issues.append('Native proofGraph still has repairs, holds or a blocker')
    config_paths = [ROOT / n for n in CONFIGS if (ROOT / n).exists()]
    binding_paths = config_paths + [ROOT / 'evidence/owner-reuse/manifest.json']
    binding_paths += [inside(x['source']) for x in owner['modules']]
    binding_paths += [ROOT / 'translations' / (n + '.json') for n in ids if (ROOT / 'translations' / (n + '.json')).exists()]
    external = ROOT / 'evidence/external-lean-verifications.json'
    if external.exists():
        binding_paths.append(external)
    return state, owner, {'ready': not issues, 'plan_count': len(ids),
                           'native_proved_count': sum(n in state['proved'] for n in ids),
                           'pending': [n for n in ids if n not in state['proved']],
                           'issues': issues, 'graph_input_sha256': current_hash,
                           'endpoints': endpoints, 'bindings': hashes(binding_paths)}


def require_ready(report):
    if not report['ready']:
        raise ValueError('Native readiness failed:\n' + '\n'.join(report['issues']))


def run_dir(name):
    path = inside(name)
    if not path.is_relative_to(ROOT / 'evidence/replay') or path == ROOT / 'evidence/replay':
        raise ValueError('Use a new run directory below evidence/replay/')
    return path


def frozen(run):
    saved = load(run / 'native-ready.json')
    state, owner, now = inspect_native(check_artifacts=False)
    require_ready(now)
    if (now['graph_input_sha256'] != saved['graph_input_sha256'] or
            now['endpoints'] != saved['endpoints'] or now['bindings'] != saved['bindings']):
        raise ValueError('Native inputs changed since prepare; create a new ready run')
    verify_hashes(saved['bindings'])
    verify_hashes(saved['aggregate'])
    for n, rec in saved['endpoints'].items():
        if sha(run / 'native-receipts' / (n + '-compile.json')) != rec['receipt_sha256']:
            raise ValueError('Frozen native receipt changed: ' + n)
    return state, owner, saved


def artifacts(state, owner):
    module = state['input'].get('moduleRoot', 'Proofs')
    modules = [module] + [module + '.' + i['id'] for i in state['plan']['items']]
    modules += [x['module'] for x in owner['modules']]
    files = []
    for name in modules:
        stem = ROOT / BUILD / name.replace('.', '/')
        if not Path(str(stem) + '.olean').is_file():
            raise ValueError('Missing built artifact: ' + name)
        files += [Path(str(stem) + suffix) for suffix in SUFFIXES if Path(str(stem) + suffix).is_file()]
    return hashes(files)


def header_imports(source):
    """Read the import header, skipping Lean's nested comments, fail closed."""
    text, pos, imports = source.read_text(), 0, []
    while pos < len(text):
        if text[pos].isspace():
            pos += 1
        elif text.startswith('--', pos):
            end = text.find('\n', pos)
            pos = len(text) if end < 0 else end + 1
        elif text.startswith('/-', pos):
            depth, pos = 1, pos + 2
            while depth and pos < len(text):
                if text.startswith('/-', pos):
                    depth, pos = depth + 1, pos + 2
                elif text.startswith('-/', pos):
                    depth, pos = depth - 1, pos + 2
                else:
                    pos += 1
            if depth:
                raise ValueError('Unclosed header comment: ' + str(source))
        else:
            end = text.find('\n', pos)
            end = len(text) if end < 0 else end
            line = text[pos:end].split('--', 1)[0].strip()
            if line in ('module', 'prelude'):
                pos = end
                continue
            match = re.fullmatch(r'(?:(?:public|meta|private)\s+)*import\s+(.+)', line)
            if not match:
                break
            names = match[1].split()
            if names and names[0] == 'all':
                names = names[1:]
            if not names or any(not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*', n) for n in names):
                raise ValueError('Unsupported import header: ' + str(source) + ': ' + line)
            imports.extend(names)
            pos = end
    return imports


def sequential_modules(state, owner):
    """Actual local import order, not manifest/plan order; no build runs here."""
    root = state['input'].get('moduleRoot', 'Proofs')
    sources = {x['module']: inside(x['source']) for x in owner['modules']}
    sources.update({root + '.' + i['id']: ROOT / root / (i['id'] + '.lean')
                    for i in state['plan']['items']})
    sources[root] = ROOT / (root + '.lean')
    edges, external = {}, set()
    for name, source in sources.items():
        edges[name] = []
        for dep in header_imports(source):
            if dep in sources:
                edges[name].append(dep)
            elif any(dep == p or dep.startswith(p + '.') for p in (root, 'MackeyDiagrams', 'Proofs')):
                raise ValueError('Local import outside frozen closure: ' + name + ' -> ' + dep)
            elif not any(dep == p or dep.startswith(p + '.') for p in ('Init', 'Lean', 'Std')):
                external.add(dep)
    order, visited, active = [], set(), set()
    def visit(name):
        if name in active:
            raise ValueError('Local import cycle at ' + name)
        if name in visited:
            return
        active.add(name)
        for dep in edges[name]:
            visit(dep)
        active.remove(name)
        visited.add(name)
        order.append(name)
    for name in sources:
        visit(name)
    return order, sorted(external)


def verified_build_logs(build):
    for step in build.get('steps', []):
        if sha(inside(step['log'])) != step['log_sha256']:
            raise ValueError('Changed sequential build log: ' + step['log'])


def exact_endpoint_guards(state, include_definition_values=False):
    """Generate strict accepted-type guards and optional duplicate body equalities."""
    lines = ['set_option autoImplicit false',
             'set_option relaxedAutoImplicit false',
             'set_option maxHeartbeats 2000000',
             'set_option maxRecDepth 10000',
             'set_option synthInstance.maxHeartbeats 200000',
             'noncomputable section']
    definitions = 0
    for item in state['plan']['items']:
        name = item['id']
        statement = state['translations'].get(name) or state.get('proofStatements', {}).get(name)
        if not statement or not statement.get('type'):
            raise ValueError('Missing exact accepted endpoint: ' + name)
        endpoint = statement['type']
        lines.append('-- Exact accepted endpoint: ' + name)
        lines.append('example : (' + endpoint + ') := @_root_.' + name)
        if item['kind'] == 'definition' and include_definition_values:
            if statement.get('value') is None:
                raise ValueError('Missing accepted definition body: ' + name)
            lines.append('example : @_root_.' + name + ' = (show (' + endpoint +
                         ') from (' + statement['value'] + ')) := by rfl')
            definitions += 1
    lines.append('end')
    return '\n\n'.join(lines) + '\n', definitions


def reviewed_definition_source_matches(state):
    """Bind every generated definition to its reviewed type and body verbatim.

    Ignore layout whitespace only. Kernel compilation checks these bodies in
    their actual module context; separate function-equality examples are optional.
    """
    result = {}
    for item in state['plan']['items']:
        if item['kind'] != 'definition':
            continue
        name = item['id']
        statement = state['translations'][name]
        source = ROOT / state['input'].get('moduleRoot', 'Proofs') / (name + '.lean')
        text = source.read_text()
        start = re.search(r'\bdef\s+' + re.escape(name) + r'\s*:', text)
        if start is None or statement.get('value') is None:
            raise ValueError('Missing reviewed definition declaration: ' + name)
        expected = 'def ' + name + ' : (' + statement['type'] + ') := (' + statement['value'] + ')'
        if re.sub(r'\s+', '', text[start.start():]) != re.sub(r'\s+', '', expected):
            raise ValueError('Definition type/body differs from reviewed source: ' + name)
        result[name] = {'source': str(source.relative_to(ROOT)), 'source_sha256': sha(source),
                        'type_sha256': hashlib.sha256(statement['type'].encode()).hexdigest(),
                        'value_sha256': hashlib.sha256(statement['value'].encode()).hexdigest(),
                        'match': 'exact declaration suffix, ignoring layout whitespace only'}
    return result


def execute(command, log, resource_slice):
    # Standalone lock; no dependency on engine shell scripts. No call here is
    # reachable from preflight or prepare.
    identity = hashlib.sha256(str(ROOT.resolve()).encode()).hexdigest()[:16]
    lock = Path(os.environ.get('XDG_RUNTIME_DIR', tempfile.gettempdir())) / ('leanworkflow-' + identity + '.compile.lock')
    actual = (['systemd-run', '--user', '--scope', '--quiet', '--slice=' + resource_slice] if resource_slice else []) + command
    env = os.environ.copy()
    env['LEAN_NUM_THREADS'] = '1'
    with lock.open('a') as handle:
        fcntl.flock(handle, fcntl.LOCK_EX)
        with log.open('w') as stream:
            result = subprocess.run(actual, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT)
    return {'command': actual, 'exit_code': result.returncode, 'log_sha256': sha(log),
            'log': str(log.relative_to(ROOT)), 'cwd': '.', 'environment': {'LEAN_NUM_THREADS': '1'}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['preflight', 'prepare', 'build', 'audit', 'status', 'archive'])
    parser.add_argument('--run', help='new/frozen project-relative evidence/replay/NAME')
    parser.add_argument('--output', help='new project-relative archive path')
    parser.add_argument('--slice', default='', help='optional existing user systemd resource slice')
    parser.add_argument('--json', action='store_true')
    parser.add_argument('--definition-value-guards', action='store_true',
                        help='optional audit-only duplicate kernel equality examples for definition bodies')
    parser.add_argument('--axioms-only', action='store_true',
                        help='audit rebuilt artifacts; retain copied-type examples as separate diagnostics')
    args = parser.parse_args()
    if args.command == 'preflight':
        _, _, report = inspect_native()
        if args.json:
            print(json.dumps(report, ensure_ascii=False, indent=2))
        else:
            print(('READY' if report['ready'] else 'INCOMPLETE') + ': ' +
                  str(report['native_proved_count']) + '/' + str(report['plan_count']) + ' endpoints have native proof credit')
            print('Pending: ' + (', '.join(report['pending']) or '(none)'))
            for issue in report['issues']:
                print('- ' + issue)
        return 0 if report['ready'] else 1
    if not args.run:
        parser.error('--run is required')
    run = run_dir(args.run)
    if args.command == 'prepare':
        state, _, report = inspect_native()
        require_ready(report)  # No aggregate or run directory is written before this gate.
        if run.exists():
            raise ValueError('Preserve previous evidence; choose a new run directory')
        module = state['input'].get('moduleRoot', 'Proofs')
        aggregate = ROOT / (module + '.lean')
        expected = [module + '.' + i['id'] for i in state['plan']['items']]
        old = aggregate.read_text() if aggregate.exists() else ''
        active = [line.strip() for line in old.splitlines() if line.strip() and not line.strip().startswith('--')]
        if active and (len(active) != len(expected) or set(active) != {'import ' + m for m in expected}):
            raise ValueError('Existing aggregate contains other content; refusing to overwrite it')
        if not active:
            aggregate.write_text('-- Aggregate generated only after complete native verification.\n' + ''.join('import ' + m + '\n' for m in expected))
        run.mkdir(parents=True)
        (run / 'native-receipts').mkdir()
        for n, rec in report['endpoints'].items():
            (run / 'native-receipts' / (n + '-compile.json')).write_bytes(inside(rec['receipt']).read_bytes())
        report['aggregate'] = hashes([aggregate])
        dump(run / 'native-ready.json', report)
        print('Prepared frozen native snapshot and aggregate; no build or audit has run.')
        return 0
    state, owner, saved = frozen(run)
    if args.command == 'build':
        if (run / 'build.json').exists():
            raise ValueError('Build evidence already exists; preserve it and choose a new run')
        order, external = sequential_modules(state, owner)
        result = {'exit_code': None, 'steps': [], 'module_order': order,
                  'external_default_facet_preflight': external}
        dump(run / 'build.json', result)
        commands = []
        if external:
            commands.append(('external-cache-preflight', ['lake', '--no-build', 'build'] + ['+' + m for m in external]))
        commands += [(m, ['lake', 'build', '+' + m]) for m in order]
        commands.append(('library-up-to-date', ['lake', '--no-build', 'build', state['input'].get('moduleRoot', 'Proofs')]))
        summary = run / 'build.log'
        summary.write_text('Sequential default-facet builds; external dependencies must already be up to date.\n')
        for number, (target, command) in enumerate(commands):
            step = execute(command, run / f'build-{number:03d}.log', args.slice)
            step['target'] = target
            result['steps'].append(step)
            with summary.open('a') as stream:
                stream.write(json.dumps(step, ensure_ascii=False) + '\n')
            result['exit_code'] = step['exit_code'] if step['exit_code'] else None
            result['log_sha256'] = sha(summary)
            dump(run / 'build.json', result)
            if step['exit_code']:
                reason = ('Pinned external default facets are missing/stale; restore their exact cache, do not rebuild upstream.'
                          if target == 'external-cache-preflight' else 'Sequential Lake build/up-to-date check failed.')
                raise ValueError(reason + ' Full per-command output retained.')
        result['exit_code'] = 0
        frozen(run)
        result['artifacts'] = artifacts(state, owner)
        dump(run / 'build.json', result)
        print('Lake build recorded; separate imported-artifact audit is still required.')
        return 0
    build = load(run / 'build.json')
    if build['exit_code'] != 0 or sha(run / 'build.log') != build['log_sha256']:
        raise ValueError('No matching successful standalone Lake build receipt')
    verified_build_logs(build)
    verify_hashes(build['artifacts'])
    if args.command == 'audit':
        if (run / 'final.json').exists() or (run / 'AX.lean').exists():
            raise ValueError('Audit evidence already exists; preserve this run')
        module = state['input'].get('moduleRoot', 'Proofs')
        names = [i['id'] for i in state['plan']['items']] + OWNER_NAMES
        audit = run / 'AX.lean'
        definition_sources = reviewed_definition_source_matches(state)
        guards, definition_count = ('', 0) if args.axioms_only else exact_endpoint_guards(state, args.definition_value_guards)
        audit.write_text('import ' + module + '\n\n' + guards + '\n' +
                         ''.join('#print axioms ' + n + '\n' for n in names))
        command = ['timeout', '--kill-after=5s', '600s', 'lake', 'env', 'lean', '-j1',
                   '-o', str((run / 'AX.olean').relative_to(ROOT)), str(audit.relative_to(ROOT))]
        result = execute(command, run / 'AX.log', args.slice)
        dump(run / 'audit.json', result)
        output = (run / 'AX.log').read_text()
        if result['exit_code'] or any(not accepted_axioms(output, n) for n in names):
            raise ValueError('Separate recursive axiom audit failed; full output retained')
        frozen(run)
        verify_hashes(build['artifacts'])
        record = {'ok': True, 'time_utc': datetime.now(timezone.utc).isoformat(),
                  'native_or_official_credit': False, 'native_graph_input_sha256': saved['graph_input_sha256'],
                  'artifacts': build['artifacts'], 'sources': hashes([inside(x['source']) for x in saved['endpoints'].values()]),
                  'audit_declarations': names, 'permitted_axioms': sorted(ALLOWED),
                  'exact_accepted_types': 0 if args.axioms_only else len(state['plan']['items']),
                  'exact_accepted_definition_values': definition_count,
                  'reviewed_definition_source_matches': definition_sources,
                  'strict_auto_implicit': not args.axioms_only,
                  'evidence': hashes([run / 'native-ready.json', run / 'build.json', run / 'build.log',
                                      run / 'audit.json', audit, run / 'AX.log', run / 'AX.olean'] +
                                     [inside(step['log']) for step in build.get('steps', [])])}
        dump(run / 'final.json', record)
        print('Standalone current-output build and recursive audit recorded; native receipts preserved.')
        return 0
    final = load(run / 'final.json')
    if final.get('ok') is not True or final['native_graph_input_sha256'] != saved['graph_input_sha256']:
        raise ValueError('Final replay receipt is not current')
    verify_hashes(final['artifacts'])
    verify_hashes(final['sources'])
    verify_hashes(final['evidence'])
    expected_names = [i['id'] for i in state['plan']['items']] + OWNER_NAMES
    if (load(run / 'audit.json')['exit_code'] != 0 or final['audit_declarations'] != expected_names or
            any(not accepted_axioms((run / 'AX.log').read_text(), n) for n in expected_names)):
        raise ValueError('Final recursive standard-three evidence is missing or failed')
    if args.command == 'status':
        print('READY: complete current native graph plus standalone build and recursive audit; no official acceptance implied.')
        return 0
    if not args.output:
        parser.error('--output is required for archive')
    output = inside(args.output)
    if output.exists() or Path(str(output) + '.sha256.json').exists():
        raise ValueError('Archive already exists; refusing to overwrite it')
    # Positive allowlist: no Mathlib tree, environment files, arbitrary state or credentials.
    files = [inside(n) for n in final['artifacts']] + [inside(n) for n in saved['bindings']
             if n in CONFIGS or n.startswith('vendor/mackey-core/')]
    files += [inside(x['source']) for x in saved['endpoints'].values()] + [inside(n) for n in saved['aggregate']]
    files += [run / n for n in ['native-ready.json', 'build.json', 'build.log', 'audit.json', 'AX.lean', 'AX.log', 'AX.olean', 'final.json']]
    files += [inside(step['log']) for step in build.get('steps', [])]
    files += list((run / 'native-receipts').glob('*-compile.json'))
    files += [ROOT / 'evidence/owner-reuse/manifest.json', ROOT / 'scripts/prepare-owner.py', Path(__file__).resolve(), ROOT / 'docs/replay.md']
    records = hashes(files)
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as temp:
        meta = Path(temp)
        dump(meta / 'ARTIFACT_MANIFEST.json', {'files_sha256': records, 'toolchain': state['input']['lean'],
                                            'mathlib': state['input']['mathlib'], 'owner_revision': OWNER_REV,
                                            'excludes': ['Mathlib/dependency caches', 'state.json', 'translations/',
                                                         'credentials', 'unrelated project files']})
        (meta / 'RESTORE.md').write_text('This archive is an overlay, not a standalone source repository.\n'
            'Use a full clean matching release checkout, including state.json, translations, and native receipts.\n'
            'Verify the published archive SHA256, inspect its paths, overlay it into that checkout, and verify\n'
            'ARTIFACT_MANIFEST.json hashes. Install lean-toolchain with elan and restore pinned dependencies\n'
            'with `lake exe cache get`; no Mathlib cache or credentials are included. Then run:\n'
            f'`python3 scripts/replay.py status --run {run.relative_to(ROOT)}`\n'
            'This checks the preserved native authorization plus the archived post-Lake build/audit chain.\n'
            'Strict native preflight still requires historical native artifact bytes and can reject post-Lake\n'
            'outputs. Do not run prepare on a bare clone; see docs/replay.md for the two workflows.\n'
            'The full repository plus this overlay is the deliverable; no official acceptance is implied.\n')
        with tarfile.open(output, 'w:gz', dereference=True) as archive:
            for f in sorted(set(files)):
                inside(str(f.relative_to(ROOT)))
                archive.add(f, arcname=str(f.relative_to(ROOT)), recursive=False)
            for f in meta.iterdir():
                archive.add(f, arcname=f.name, recursive=False)
    verify_hashes(records)
    dump(Path(str(output) + '.sha256.json'), {'archive_sha256': sha(output), 'files_sha256': records})
    print('Prepared allowlisted artifact archive: ' + str(output.relative_to(ROOT)))
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, TypeError) as error:
        print('NOT READY: ' + str(error), file=sys.stderr)
        sys.exit(1)
