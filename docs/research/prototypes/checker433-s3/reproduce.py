#!/usr/bin/env python3
"""Replay the helper and audit with nonblocking compiler-slot acquisition."""
import json
import os
from pathlib import Path
import subprocess

DIRECTORY = Path(__file__).resolve().parent
PROJECT = DIRECTORY.parents[3]
environment = os.environ.copy()
environment["LEAN_PATH"] = (DIRECTORY / "lean-path.txt").read_text().strip()
for command_name, log_name in [
    ("attempt-2-command.json", "replay-compile.log"),
    ("audit-command.json", "replay-recursive-axioms.log"),
]:
    if command_name.startswith("audit"):
        environment["LEAN_PATH"] = str(PROJECT) + ":" + environment["LEAN_PATH"]
    command = json.loads((DIRECTORY / command_name).read_text())
    with (DIRECTORY / log_name).open("w") as stream:
        result = subprocess.run(command, cwd=PROJECT, env=environment,
                                stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode == 75:
        raise SystemExit("Compiler slot busy; yielding to native workers. Retry later.")
    if result.returncode:
        raise SystemExit(f"{command_name}: exit {result.returncode}; see {log_name}")
print("Checker helper and recursive axiom audit replayed successfully.")
