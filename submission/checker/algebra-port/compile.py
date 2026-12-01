#!/usr/bin/env python3
"""Sequential checker port compilation. Never queue behind native workers."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import time

ROOT = Path(__file__).resolve().parent
NAMES = ["ComplexS3GroupAlgebraData", "SymmetricInvolutiveFrobeniusData",
         "FiniteGroupAlgebraIdentityTrace", "InversionEigenspaceDescription",
         "GroupBasisTraceDuality", "AllAlgebraAndBasisHypotheses", "AxiomAudit"]
parser = argparse.ArgumentParser()
parser.add_argument("targets", nargs="*", choices=NAMES)
parser.add_argument("--slot-waits", type=int, default=40)
args = parser.parse_args()
environment = os.environ.copy()
environment["LEAN_PATH"] = (ROOT / "docs/provenance/lean-path.txt").read_text().strip()
for name in args.targets or NAMES:
    time.sleep(2)  # Let queued native workers acquire the lock first.
    command = json.loads((ROOT / "commands" / (name + ".json")).read_text())
    counter = 1
    while (ROOT / "logs" / (name + f"-attempt-{counter}.json")).exists():
        counter += 1
    output_file = ROOT / "logs" / (name + f"-attempt-{counter}.log")
    busy = 0
    while True:
        with output_file.open("w") as stream:
            result = subprocess.run(command, cwd=ROOT, env=environment,
                                    stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode != 75:
            break
        busy += 1
        (ROOT / "logs" / (name + "-slot-waits.json")).write_text(json.dumps({
            "attempt": counter, "busy_nonblocking_acquisitions": busy,
            "no_compiler_launched_when_busy": True}, indent=2) + "\n")
        if busy >= args.slot_waits:
            raise SystemExit(f"{name}: compiler slot remained busy; native workers kept priority")
        time.sleep(30)
    record = {"command": command, "cwd": str(ROOT), "exit_code": result.returncode,
              "log": str(output_file.relative_to(ROOT)), "busy_nonblocking_acquisitions": busy}
    (ROOT / "logs" / (name + f"-attempt-{counter}.json")).write_text(json.dumps(record, indent=2)+"\n")
    print(name + ": compiler exit " + str(result.returncode), flush=True)
    print(output_file.read_text(), flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
