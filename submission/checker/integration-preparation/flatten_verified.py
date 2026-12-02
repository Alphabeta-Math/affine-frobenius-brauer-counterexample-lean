"""Deterministic support-only flattening draft. Never emits OMA.disproof.

Current manifest intentionally blocks emission until all native and checker
closure sources are verified. No Lean invocation or proof credit is performed.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
cli = argparse.ArgumentParser()
cli.add_argument("--emit-support-fragment", action="store_true")
args = cli.parse_args()
manifest = json.loads((HERE / "manifest.json").read_text())
missing = manifest["remaining_module_verification"]
if missing or not manifest["accepted_final_type_migrated"]:
    raise SystemExit("BLOCKED, no support emitted: " + ", ".join(missing or ["final type not migrated"]))
if not args.emit_support_fragment:
    raise SystemExit("Closure metadata ready; emission requires explicit --emit-support-fragment. No proof emitted.")

allowed_options = {"maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats", "synthInstance.maxSize"}
declaration = re.compile(r"^(?:(?:private|protected|noncomputable)\s+)*(?:def|abbrev|theorem|lemma|structure|class|inductive|instance)\b")
mathlib = set()
bodies = []
source_map = []
for row in manifest["modules"]:
    assert row["available"], row["id"]
    record = row["checker"]
    path = ROOT / record["path"]
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == record["sha256"], "Source changed: " + str(path)
    text = raw.decode()
    # No textual precedence rewrite of RightTokenClosure is attempted here.
    if re.search(r"(?m)^(?:local )?(?:notation|infix[rl]?)\b|^set_option quotPrecheck", text):
        raise SystemExit("BLOCKED: trusted syntax expansion/reverification required for " + row["id"])
    options = {}
    output = []
    attributes_pending = False
    for line in text.splitlines():
        imported = re.fullmatch(r"import (\S+)\s*", line)
        if imported:
            name = imported.group(1)
            if name.startswith("Mathlib"):
                mathlib.add(name)
            else:
                assert name.startswith("BrauerCounterexample.") and name.split(".")[-1] in manifest["dependency_order"]
            continue
        option = re.fullmatch(r"set_option (\S+) (\d+)\s*", line)
        if option:
            assert option.group(1) in allowed_options, "Unsupported global option"
            options[option.group(1)] = option.group(2)
            continue
        if line.startswith("set_option ") and not line.rstrip().endswith(" in"):
            raise SystemExit("BLOCKED: review unsupported global option in " + row["id"])
        if line.startswith("@["):
            if not re.match(r"^@\[(?:simp|local simp)\]", line):
                raise SystemExit("BLOCKED: unsupported declaration attribute")
            if not attributes_pending:
                output.extend("set_option " + k + " " + v + " in" for k, v in sorted(options.items()))
            attributes_pending = not bool(re.search(r"\b(?:theorem|lemma|def|abbrev)\b", line))
        elif declaration.match(line):
            if not attributes_pending:
                output.extend("set_option " + k + " " + v + " in" for k, v in sorted(options.items()))
            attributes_pending = False
        output.append(line)
    body = "\n".join(output) + "\n"
    # Fail closed on owner imports/commands. Real linter and Lean replay remain required.
    if re.search(r"\bMackeyDiagrams\b|(?m:^attribute\b)|(?m:^#)", body):
        raise SystemExit("BLOCKED: unsupported final-file command/dependency")
    bodies.append("/- Source: " + record["path"] + " SHA256 " + record["sha256"] + " -/\n" + body)
    source_map.append({"id": row["id"], "input": record,
                       "flattened_body_sha256": hashlib.sha256(body.encode()).hexdigest()})

header = "import OMAStatements.S_arxiv_2403_09103\n" + "".join("import " + i + "\n" for i in sorted(mathlib))
text = header + "\n/- SUPPORT ONLY. No final OMA.disproof is generated. Not a submission. -/\n\n" + "\n".join(bodies)
assert "theorem OMA.disproof" not in text
assert len(text.encode()) <= 512 * 1024, "File-size exception/size repair must be separately assessed"
path = HERE / "verified-closure.support-fragment"
path.write_text(text)
(HERE / "flattened-source-map.json").write_text(json.dumps(source_map, indent=2) + "\n")
print("Support fragment only:", path)
