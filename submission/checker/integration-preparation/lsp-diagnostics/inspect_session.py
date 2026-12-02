#!/usr/bin/env python3
"""Read a live session's durable state; does not send LSP or launch processes."""
from pathlib import Path
import argparse
import json
import time

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('session', type=Path)
    args = parser.parse_args()
    state = json.loads((args.session / 'state.json').read_text())
    marker = state.get('last_Through_declaration_marker')
    result = {key: state.get(key) for key in ('status', 'version', 'document_sha256',
        'completed_diagnostic_versions', 'server_wrapper_exit_code')}
    result['last_Through_declaration_marker'] = marker
    if marker:
        result['seconds_since_last_Through_declaration_marker'] = round(time.monotonic() - marker['observed_monotonic_seconds'], 1)
        result['120_second_hotspot_threshold_reached'] = result['seconds_since_last_Through_declaration_marker'] >= 120
    result['diagnostic_errors'] = [entry for entry in state.get('diagnostics', []) if entry.get('severity') == 1]
    result['last_observed_stderr_markers'] = state.get('last_observed_stderr_markers', [])[-4:]
    print(json.dumps(result, indent=2, ensure_ascii=False))
