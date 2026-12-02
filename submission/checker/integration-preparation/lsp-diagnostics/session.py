#!/usr/bin/env python3
"""One root-released persistent Lean LSP session, controlled by JSON files.

No server starts without --launch and an explicit --authorization record.
"""
from pathlib import Path
import argparse
import datetime
import hashlib
import json
import os
import queue
import re
import signal
import subprocess
import threading
import time
from lsp_core import encode_message, read_message, replace_unique_suffix

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CHECKER = ROOT / 'submission/checker'
sha = lambda b: hashlib.sha256(b).hexdigest()
utc = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()


def run(args):
    assert args.launch and args.authorization
    manifest = json.loads((HERE / 'preparation.json').read_text())
    text = (ROOT / manifest['initial_document_path']).read_text()
    protected = (ROOT / manifest['protected_prefix_path']).read_text()
    assert sha(text.encode()) == manifest['initial_document_sha256']
    assert sha(protected.encode()) == manifest['protected_prefix_sha256']
    assert text.startswith(protected)
    assert (CHECKER / 'lean-toolchain').read_text().strip() == manifest['lean_toolchain']
    packages = json.loads((CHECKER / 'lake-manifest.json').read_text())['packages']
    assert next(row['rev'] for row in packages if row['name'] == 'mathlib') == manifest['mathlib_revision']
    for row in manifest['suppliers']:
        link = ROOT / row['link_path']
        assert link.resolve().is_relative_to(CHECKER)
        assert sha(link.read_bytes()) == row['sha256']
    session = args.session_dir.resolve()
    assert session.is_relative_to(HERE / 'sessions')
    session.mkdir(parents=True, exist_ok=False)
    commands = session / 'commands'
    commands.mkdir()
    (session / 'document.v1.lean').write_text(text)
    unit = 'brauer-checker-lsp-' + str(os.getpid()) + '-' + str(time.time_ns())
    command = ['systemd-run', '--user', '--scope', '--quiet', '--unit=' + unit,
        '--slice=leanworkflow-f8952ffa841e1be6.slice',
        'flock', '-w', str(args.lock_wait_seconds), '-E', '75',
        '/run/user/1000/leanworkflow-f8952ffa841e1be6.compile.lock',
        'timeout', '--signal=TERM', '--kill-after=10s', str(args.lifetime_seconds) + 's',
        manifest['lean_binary'], '--server', '-j1', '-DstderrAsMessages=false']
    env = os.environ.copy()
    env.update(LEAN_PATH=manifest['lean_path'], LEAN_NUM_THREADS='1', LEAN_IMPORT_WORKERS='1')
    # Lean's worker inherits this exact environment; the untitled URI bypasses Lake setup.
    process = subprocess.Popen(command, cwd=HERE, env=env, stdin=subprocess.PIPE,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
    events = queue.Queue()
    state = {'status': 'waiting for shared slot / initialize', 'version': 1,
        'document_sha256': sha(text.encode()), 'uri': manifest['document_uri'],
        'protected_prefix_sha256': manifest['protected_prefix_sha256'],
        'authorization': args.authorization, 'started_utc': utc(), 'command': command,
        'systemd_scope': unit + '.scope', 'compiler_started_or_waiting': True,
        'one_document_only': True, 'official_CLI_check_still_required': True,
        'completed_diagnostic_versions': [], 'diagnostics': [], 'processing': [],
        'last_observed_stderr_markers': [], 'optional_example_pass_claimed': False}
    pending = {}
    next_id = 1
    initialized = False
    stopping = False
    shutdown_deadline = None
    seen = set()
    with (session / 'rpc.in.jsonl').open('a') as inbound, \
         (session / 'rpc.out.jsonl').open('a') as outbound, \
         (session / 'events.jsonl').open('a') as journal, \
         (session / 'server.stderr.log').open('a') as stderr:
        def log(kind, value):
            journal.write(json.dumps({'time': utc(), 'kind': kind, 'value': value}, ensure_ascii=False) + '\n')
            journal.flush()

        def save():
            temporary = session / 'state.json.tmp'
            temporary.write_text(json.dumps(state, indent=2, ensure_ascii=False) + '\n')
            temporary.replace(session / 'state.json')

        def send(message):
            if message.get('method') == 'textDocument/didChange':
                changes = message['params']['contentChanges']
                assert changes and all('range' in change for change in changes)
            process.stdin.write(encode_message(message))
            process.stdin.flush()
            record = json.loads(json.dumps(message))
            if record.get('method') == 'textDocument/didOpen':
                document = record['params']['textDocument']
                document['text_sha256'] = sha(document.pop('text').encode())
            outbound.write(json.dumps({'time': utc(), 'message': record}, ensure_ascii=False) + '\n')
            outbound.flush()

        def request(method, params, metadata=None):
            nonlocal next_id
            identifier = next_id
            next_id += 1
            pending[identifier] = {'method': method, 'version': state['version'], **(metadata or {})}
            send({'jsonrpc': '2.0', 'id': identifier, 'method': method, 'params': params})
            return identifier

        def reader():
            try:
                while True:
                    message = read_message(process.stdout)
                    if message is None:
                        events.put(('eof', None))
                        return
                    events.put(('message', message))
            except Exception as error:
                events.put(('reader_error', repr(error)))

        def stderr_reader():
            for line in iter(process.stderr.readline, b''):
                events.put(('stderr', line.decode('utf-8', errors='replace')))

        threading.Thread(target=reader, daemon=True).start()
        threading.Thread(target=stderr_reader, daemon=True).start()
        request('initialize', {'processId': os.getpid(), 'rootUri': None,
            'capabilities': {'lean': {'incrementalDiagnosticSupport': False, 'silentDiagnosticSupport': True}},
            'initializationOptions': {'hasWidgets': False}})
        save()
        try:
            while process.poll() is None:
                try:
                    kind, value = events.get(timeout=0.1)
                except queue.Empty:
                    kind = None
                if kind == 'stderr':
                    stderr.write(value)
                    stderr.flush()
                    if any(tag in value for tag in ('RCA_PHASE', 'RCA_AXIOMS', 'PURE_THROUGH_')):
                        # Stderr has no protocol version; never use it alone as versioned proof evidence.
                        state['last_observed_stderr_markers'] = (state['last_observed_stderr_markers'] +
                            [{'observed_current_version': state['version'], 'text': value.rstrip(),
                              'observed_utc': utc(), 'observed_monotonic_seconds': time.monotonic(),
                              'stderr_version_binding': 'not guaranteed; use versioned diagnostics/barrier'}])[-80:]
                        match = re.search(r'PURE_THROUGH_DECL (before_\w+|after_forced_\w+)', value)
                        if match:
                            state['last_Through_declaration_marker'] = {
                                'name': match.group(1), 'observed_utc': utc(),
                                'observed_monotonic_seconds': time.monotonic(),
                                'observed_current_version': state['version']}
                        save()
                elif kind == 'message':
                    inbound.write(json.dumps({'time': utc(), 'message': value}, ensure_ascii=False) + '\n')
                    inbound.flush()
                    method = value.get('method')
                    if method and 'id' in value:
                        # Minimal standard client responses; no filesystem writes or rebuild requests.
                        result = [None for _ in value.get('params', {}).get('items', [])] if method == 'workspace/configuration' else None
                        send({'jsonrpc': '2.0', 'id': value['id'], 'result': result})
                    elif method == 'textDocument/publishDiagnostics':
                        params = value['params']
                        if params.get('version', state['version']) == state['version']:
                            state['diagnostics'] = params.get('diagnostics', [])
                            state['diagnostics_version'] = params.get('version')
                            save()
                    elif method == '$/lean/fileProgress':
                        params = value['params']
                        if params['textDocument']['version'] == state['version']:
                            state['processing'] = params['processing']
                            save()
                    elif 'id' in value:
                        metadata = pending.pop(value['id'], {})
                        log('response', {'request': metadata, 'response': value})
                        if metadata.get('method') == 'initialize':
                            if 'error' in value:
                                raise RuntimeError('initialize failed: ' + json.dumps(value['error']))
                            initialized = True
                            send({'jsonrpc': '2.0', 'method': 'initialized', 'params': {}})
                            send({'jsonrpc': '2.0', 'method': 'textDocument/didOpen', 'params': {
                                'textDocument': {'uri': state['uri'], 'languageId': 'lean', 'version': 1, 'text': text},
                                'dependencyBuildMode': 'never'}})
                            state['status'] = 'document open; elaboration running'
                            request('textDocument/waitForDiagnostics', {'uri': state['uri'], 'version': 1})
                        elif metadata.get('method') == 'textDocument/waitForDiagnostics' and 'error' not in value:
                            version = metadata['version']
                            if version not in state['completed_diagnostic_versions']:
                                state['completed_diagnostic_versions'].append(version)
                            if version == state['version']:
                                state['status'] = 'diagnostics complete for current document version'
                        elif metadata.get('method') == 'shutdown':
                            send({'jsonrpc': '2.0', 'method': 'exit', 'params': {}})
                        save()
                elif kind in ('reader_error', 'eof'):
                    log(kind, value)
                    if kind == 'reader_error':
                        raise RuntimeError(value)
                for path in sorted(commands.glob('*.json')):
                    if path.name in seen:
                        continue
                    seen.add(path.name)
                    result_path = session / (path.stem + '.result.json')
                    try:
                        control = json.loads(path.read_text())
                        action = control['action']
                        if action == 'status':
                            result = dict(state)
                        elif action == 'replace_unique':
                            assert initialized and not stopping
                            assert control['expected_version'] == state['version']
                            assert control['expected_source_sha256'] == sha(text.encode())
                            updated, change = replace_unique_suffix(text, protected, control['old'], control['new'])
                            for identifier, metadata in list(pending.items()):
                                if metadata['method'] == 'textDocument/waitForDiagnostics':
                                    send({'jsonrpc': '2.0', 'method': '$/cancelRequest', 'params': {'id': identifier}})
                            state['version'] += 1
                            text = updated
                            state.update(document_sha256=sha(text.encode()), diagnostics=[], processing=[],
                                status='suffix range edit sent; elaboration running')
                            (session / ('document.v' + str(state['version']) + '.lean')).write_text(text)
                            send({'jsonrpc': '2.0', 'method': 'textDocument/didChange', 'params': {
                                'textDocument': {'uri': state['uri'], 'version': state['version']},
                                'contentChanges': [change]}})
                            request('textDocument/waitForDiagnostics', {'uri': state['uri'], 'version': state['version']})
                            result = {'version': state['version'], 'source_sha256': state['document_sha256'],
                                'change': change, 'protected_prefix_unchanged': True}
                            log('range_edit', result)
                            save()
                        elif action == 'wait':
                            assert initialized
                            result = {'request_id': request('textDocument/waitForDiagnostics',
                                {'uri': state['uri'], 'version': state['version']})}
                        elif action == 'plain_goal':
                            assert initialized
                            result = {'request_id': request('$/lean/plainGoal',
                                {'textDocument': {'uri': state['uri']}, 'position': control['position']})}
                        elif action == 'shutdown':
                            stopping = True
                            shutdown_deadline = time.monotonic() + 15
                            result = {'request_id': request('shutdown', {})} if initialized else {'terminated_before_initialize': True}
                            if not initialized:
                                process.terminate()
                        elif action == 'abort':
                            raise KeyboardInterrupt()
                        else:
                            raise ValueError('unsupported control action')
                        result_path.write_text(json.dumps({'ok': True, 'result': result}, indent=2, ensure_ascii=False) + '\n')
                    except KeyboardInterrupt:
                        raise
                    except Exception as error:
                        result_path.write_text(json.dumps({'ok': False, 'error': repr(error)}, indent=2) + '\n')
                if shutdown_deadline and time.monotonic() > shutdown_deadline:
                    raise TimeoutError('graceful shutdown deadline')
        except BaseException as error:
            state['client_error_or_abort'] = repr(error)
            log('client_error_or_abort', repr(error))
        finally:
            if process.poll() is None:
                # Stop exactly this session's cgroup, including its one file worker.
                try:
                    subprocess.run(['systemctl', '--user', 'stop', unit + '.scope'], timeout=15,
                        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                except subprocess.TimeoutExpired:
                    state['scope_stop_timed_out'] = True
                    try:
                        subprocess.run(['systemctl', '--user', 'kill', '--kill-whom=all',
                            '--signal=KILL', unit + '.scope'], timeout=5,
                            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                    except subprocess.TimeoutExpired:
                        state['scope_kill_timed_out'] = True
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait(timeout=5)
            state['status'] = 'server session stopped'
            state['server_wrapper_exit_code'] = process.returncode
            state['completed_utc'] = utc()
            state['compiler_started_or_waiting'] = False
            state['LSP_diagnostics_are_not_final_official_kernel_credit'] = True
            save()
    print(json.dumps({'session': str(session), 'exit_code': process.returncode, 'status': state['status']}))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--launch', action='store_true', required=True)
    parser.add_argument('--authorization', required=True)
    parser.add_argument('--session-dir', type=Path, required=True)
    parser.add_argument('--lock-wait-seconds', type=int, default=600)
    parser.add_argument('--lifetime-seconds', type=int, default=1800)
    arguments = parser.parse_args()
    assert 1 <= arguments.lock_wait_seconds <= 600
    assert 1 <= arguments.lifetime_seconds <= 7200
    run(arguments)
