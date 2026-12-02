#!/usr/bin/env python3
"""Atomically enqueue one JSON control command for an already released session."""
from pathlib import Path
import argparse
import json
import time

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('session', type=Path)
    parser.add_argument('command_json', type=Path)
    args = parser.parse_args()
    control = json.loads(args.command_json.read_text())
    assert control['action'] in ('status', 'replace_unique', 'wait', 'plain_goal', 'shutdown', 'abort')
    directory = args.session.resolve() / 'commands'
    assert directory.is_dir()
    stamp = str(time.time_ns())
    temporary = directory / (stamp + '.tmp')
    target = directory / (stamp + '.json')
    temporary.write_text(json.dumps(control, indent=2, ensure_ascii=False) + '\n')
    temporary.replace(target)
    print(target)
