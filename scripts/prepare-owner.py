#!/usr/bin/env python3
"""Prepare exact owner imports; reuse matching artifacts and audit used declarations."""
from pathlib import Path
import fcntl, hashlib, json, os, re, subprocess, sys, datetime

ROOT = Path(__file__).resolve().parents[1]
RECORD = ROOT / "evidence/owner-reuse/manifest.json"
META = json.loads(RECORD.read_text())
MODULES = {x["module"]: x for x in META["modules"]}
BUILD = ROOT / ".lake/build/lib/lean"
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def run(args):
    p = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(f"{args!r} exited {p.returncode}:\n{p.stdout}")
    return p.stdout

if (ROOT/"lean-toolchain").read_text().strip() != META["lean"]:
    raise RuntimeError("Owner reuse requires the recorded native Lean version")
pins = json.loads((ROOT/"lake-manifest.json").read_text())
if not any(p.get("name") == "mathlib" and p.get("rev") == META["mathlib"] for p in pins["packages"]):
    raise RuntimeError("Owner reuse requires the recorded Mathlib revision")
for x in MODULES.values():
    if sha(ROOT/x["source"]) != x["source_sha256"]:
        raise RuntimeError("Owner source changed: " + x["source"])
runtime = Path(os.environ.get("XDG_RUNTIME_DIR", "/tmp"))
lock = runtime / ("leanworkflow-" + hashlib.sha256(str(ROOT).encode()).hexdigest()[:16] + ".compile.lock")
lock.parent.mkdir(parents=True, exist_ok=True)
order, active, seen = [], set(), set()
def visit(m):
    if m in seen: return
    if m in active: raise RuntimeError("Owner import cycle: " + m)
    active.add(m)
    for line in (ROOT/MODULES[m]["source"]).read_text().splitlines():
        hit = re.match(r"\s*(?:public\s+)?import\s+(.+)", line)
        if hit:
            for dep in hit[1].split():
                if dep in MODULES: visit(dep)
    active.remove(m); seen.add(m); order.append(m)
for m in MODULES: visit(m)
actions = []
with lock.open("a") as handle:
    for m in order:
        x = MODULES[m]
        output = BUILD / (m.replace(".", "/") + ".olean")
        same = output.exists() and sha(output) == x["artifacts"]["olean"]
        if same:
            actions.append({"module": m, "action": "reused", "olean_sha256": sha(output)})
            continue
        output.parent.mkdir(parents=True, exist_ok=True)
        args = ["lake", "env", "lean", "-j1", "--root=vendor/mackey-core",
                "-o", str(output.relative_to(ROOT)), x["source"]]
        fcntl.flock(handle, fcntl.LOCK_EX)
        try: log = run(args)
        finally: fcntl.flock(handle, fcntl.LOCK_UN)
        actions.append({"module": m, "action": "compiled", "command": args, "output": log,
                        "olean_sha256": sha(output)})
    audit = ROOT / "evidence/owner-reuse/Audit.lean"
    names = ["MackeyDiagrams.DotLabel.upDrawing_basis", "MackeyDiagrams.DotLabel.downDrawing_basis",
             "MackeyDiagrams.AlgebraUpDot.eval_apply", "MackeyDiagrams.Dot.inverse", "CupCapDotSlides"]
    audit.write_text("".join("import " + m + "\n" for m in META["seeds"]) +
                     "".join("#print axioms " + n + "\n" for n in names))
    command = ["lake", "env", "lean", "-j1", str(audit.relative_to(ROOT))]
    fcntl.flock(handle, fcntl.LOCK_EX)
    try: log = run(command)
    finally: fcntl.flock(handle, fcntl.LOCK_UN)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    if "sorryAx" in log or "error:" in log: raise RuntimeError(log)
    for n in names:
        match = re.search("'" + re.escape(n) + r"' depends on axioms:\s*\[([^\]]*)\]", log)
        if match:
            actual = {a.strip() for a in match[1].split(",") if a.strip()}
            if not actual <= allowed: raise RuntimeError("Additional axioms: " + repr(actual))
        elif "'" + n + "' does not depend on any axioms" not in log:
            raise RuntimeError("Missing recursive axiom result for " + n)
    (ROOT/"evidence/owner-reuse/Audit.log").write_text(log)
    receipt = {"ok": True, "time_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
               "lean": META["lean"], "mathlib": META["mathlib"], "module_count": len(order),
               "actions": actions, "audit_command": command, "audit_sha256": sha(audit),
               "audit_log_sha256": sha(ROOT/"evidence/owner-reuse/Audit.log"),
               "native_endpoint_credit": False}
    (ROOT/"evidence/owner-reuse/replay.json").write_text(json.dumps(receipt, indent=2)+"\n")
print(f"Owner imports ready: {sum(a['action']=='reused' for a in actions)} reused, "
      f"{sum(a['action']=='compiled' for a in actions)} compiled; recursive axiom audit passed.")
