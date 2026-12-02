"""Read-only closure inspection; writes metadata only in this directory.

No Lean invocation, proof generation, native edits or proof credit.
"""
from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PORT = ROOT / "submission/checker/algebra-port"
PUBLIC = ROOT / "submission/checker/prototype/full-scope/statements/arxiv-2403.09103.lean"
state = json.loads((ROOT / "state.json").read_text())
items = {i["id"]: i for i in state["plan"]["items"]}
translations = state["translations"]
target = "RefutationOfThePrintedUniversalConjecture"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_record(path):
    return {"path": str(path.relative_to(ROOT)), "sha256": digest(path.read_bytes()),
            "bytes": path.stat().st_size}


order = []
visiting = set()


def visit(name):
    if name in order:
        return
    assert name not in visiting, "Dependency cycle"
    visiting.add(name)
    for dep in items[name]["deps"]:
        visit(dep)
    visiting.remove(name)
    order.append(name)


visit(target)
assert "RegularInductionGroupDotAndInverseBend" not in order
assert "TokenClosureFactorsThroughCommutatorQuotient" not in order
six = json.loads((PORT / "receipt.json").read_text())
presentation = json.loads((PORT / "presentation-receipt.json").read_text())
assert six["all_six_compiler_exit_codes"] == 0
assert six["separate_import_only_recursive_axiom_audit_exit_code"] == 0
assert presentation["compiler_exit_code"] == presentation["separate_imported_artifact_audit_exit_code"] == 0
assert six["mathlib"] == presentation["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474"
modules = []
all_mathlib_imports = set()
owner_hits = []
for name in order:
    row = {"id": name, "dependencies": items[name]["deps"],
           "accepted_type_sha256": digest(translations[name]["type"].encode()),
           "accepted_value_sha256": digest((translations[name]["value"] or "").encode()),
           "native_engine_source_hash": state.get("proved", {}).get(name),
           "native_verified": False, "checker_verified": False}
    native = ROOT / "BrauerCounterexample" / (name + ".lean")
    if row["native_engine_source_hash"] and native.exists():
        row["native"] = file_record(native)
        row["native_verified"] = row["native"]["sha256"] == row["native_engine_source_hash"]
        if row["native_verified"]:
            row["native_syntax_adaptation_flags"] = [line for line in native.read_text().splitlines()
                if re.match(r"^(?:local )?(?:notation|infix[rl]?)\b|^set_option quotPrecheck", line)]
    source = PORT / "BrauerCounterexample" / (name + ".lean")
    expected = six["modules"].get(name)
    if name == "AffineFrobeniusBrauerPresentation":
        expected = {"source_sha256": presentation["source_sha256"],
                    "olean_sha256": presentation["olean_sha256"]}
    if expected and source.exists():
        artifact = PORT / "out/BrauerCounterexample" / (name + ".olean")
        row["checker"] = file_record(source)
        row["checker_artifact"] = file_record(artifact)
        row["checker_verified"] = (row["checker"]["sha256"] == expected["source_sha256"] and
                                   row["checker_artifact"]["sha256"] == expected["olean_sha256"])
        text = source.read_text()
        row["imports"] = re.findall(r"^import (\S+)\s*$", text, re.M)
        for imp in row["imports"]:
            if imp.startswith("Mathlib"):
                all_mathlib_imports.add(imp)
            else:
                assert imp.startswith("BrauerCounterexample.") and imp.split(".")[-1] in order, imp
        if re.search(r"\b(?:MackeyDiagrams|RegularInductionGroupDotAndInverseBend)\b", text):
            owner_hits.append(name)
    row["available"] = row["native_verified"] and row["checker_verified"]
    modules.append(row)

snapshot = {name: {k: translations[name].get(k) for k in ["type", "value", "source", "sourceReason"]}
            for name in order}
(HERE / "accepted-types-snapshot.json").write_text(json.dumps(snapshot, ensure_ascii=False, indent=2) + "\n")


def normalize(text):
    text = text.replace("_root_.OMA.S_arxiv_2403_09103.", "_root_.")
    text = text.replace("_root_.", "")
    text = re.sub(r"Type\s+[uvwx]\b", "Type*", text)
    return re.sub(r"\s+", "", text)


def public_definition(name, end_marker):
    text = PUBLIC.read_text().split("noncomputable def " + name + " : (\n", 1)[1]
    typ, value = text.split("\n) :=\n", 1)
    value = value.split(end_marker, 1)[0]
    return typ, value


bindings = {}
for name, end in [
    ("SymmetricInvolutiveFrobeniusData", "\nset_option maxHeartbeats 6000000 in"),
    ("AffineFrobeniusBrauerPresentation", "\ndef LinearOperations")
]:
    typ, value = public_definition(name, end)
    bindings[name] = {
        "type_equal_after_namespace_universe_whitespace_normalization": normalize(typ) == normalize(snapshot[name]["type"]),
        "value_equal_after_namespace_whitespace_normalization": normalize(value) == normalize(snapshot[name]["value"]),
        "kernel_definitional_equality_checked_here": False
    }
    assert all(v for k, v in bindings[name].items() if not k.startswith("kernel"))

d = snapshot["DecoratedBrauerMatchingSet"]
prefix = d["type"].split("  Σ representative : (∀ m : Matching, Representative m),\n", 1)[0]
prefix = prefix.replace("(K : Type*) (A : Type*)", "(K : Type u) (A : Type v)")
prefix = prefix.replace("(JPlus JMinus : Type*)", "(JPlus : Type w) (JMinus : Type x)")
for name in ["SymmetricInvolutiveFrobeniusData", "AffineFrobeniusBrauerPresentation"]:
    prefix = prefix.replace("_root_." + name, "_root_.OMA.S_arxiv_2403_09103." + name)
expected = prefix + "    isBasis K (homOperations K A F (r, s))\n      (Set.range (evaluate givenRepresentative))"
actual = PUBLIC.read_text().split("noncomputable def Conjecture44 : Prop :=\n", 1)[1].split("\n\n/-!\nThe registered main", 1)[0]
bindings["DecoratedBrauerMatchingSet"] = {
    "public_conjecture_geometry_prefix_is_exact_accepted_prefix": normalize(expected) == normalize(actual),
    "native_value_directly_returns_evaluation_range": all(x in d["value"] for x in [
        "intro representative", "let render := evaluate representative", "let D := _root_.Set.range render",
        "exact ⟨representative, render, D"]),
    "same_given_certificate": "representative = givenRepresentative" in d["type"]
}
assert all(bindings["DecoratedBrauerMatchingSet"].values())
final_type = snapshot[target]["type"]
migrated = all(x in final_type for x in ["representativeFamilyType", "∀ givenRepresentative", "∃ givenRepresentative", "¬ smallUniverseInstance"])
assert not owner_hits
manifest = {
    "status": "integration preparation only; no compile, generated disproof or proof credit",
    "target": target, "dependency_order": order, "modules": modules,
    "excluded": ["RegularInductionGroupDotAndInverseBend", "TokenClosureFactorsThroughCommutatorQuotient"],
    "owner_references_in_verified_port_sources": owner_hits,
    "remaining_module_verification": [m["id"] for m in modules if not m["available"]],
    "accepted_final_type_migrated": migrated,
    "all_native_graph_and_checker_sources_closed": all(m["available"] for m in modules),
    "statement": file_record(PUBLIC), "snapshot": file_record(HERE / "accepted-types-snapshot.json"),
    "definition_connections": bindings, "mathlib_imports": sorted(all_mathlib_imports),
    "port_receipts": [file_record(PORT / "receipt.json"), file_record(PORT / "presentation-receipt.json")],
    "native_credit_granted": False,
    "final_disproof_generated": False
}
(HERE / "manifest.json").write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n")
print(json.dumps({"closure": order, "remaining": manifest["remaining_module_verification"],
                  "migrated_final_type": migrated, "bindings": bindings}, indent=2))
