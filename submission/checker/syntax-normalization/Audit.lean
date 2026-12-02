import Lean
import BrauerCounterexample.RightTokenClosure

/- DEVELOPMENT DIAGNOSTIC ONLY; not submitted proof support. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let some idx := env.getModuleIdx? `BrauerCounterexample.RightTokenClosure
    | throwError "Normalized Right module missing"
  let mut results : Array Json := #[]
  let names := env.constants.toList.filterMap fun (n, _) =>
    if env.getModuleIdxFor? n == some idx then some n else none
  let names := names.toArray.qsort Name.quickLt
  unless names.contains `RightTokenClosure && names.contains `RightTokenClosure_sourceRelations do
    throwError "Public normalized endpoints missing"
  for n in names do
    let axioms ← collectAxioms n
    for a in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Forbidden recursive axiom {a} in {n}"
    results := results.push <| Json.mkObj [("declaration", toJson n.toString),
      ("private", toJson ((privateToUserName? n).isSome)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"AUDIT {n}: {axioms}"
  let publicData ← [``RightTokenClosure_sourceRelations, ``RightTokenClosure].toArray.mapM fun n => do
    let some info := env.find? n | throwError "Endpoint vanished: {n}"
    pure <| Json.mkObj [("declaration", toJson n.toString),
      ("level_params", toJson (info.levelParams.map Name.toString)),
      ("type_expr", toJson (reprStr info.type)),
      ("value_expr", toJson (info.value? (allowOpaque := true) |>.map reprStr))]
  let output := (← IO.getEnv "RIGHT_AUDIT_OUTPUT").getD "docs/recursive-axioms.json"
  IO.FS.writeFile output ((Json.mkObj [
    ("module", toJson "BrauerCounterexample.RightTokenClosure"),
    ("declaration_count", toJson names.size),
    ("allowed_axioms", toJson (["propext", "Classical.choice", "Quot.sound"] : List String)),
    ("public_types_and_values", toJson publicData),
    ("declarations", toJson results)]).pretty ++ "\n")
