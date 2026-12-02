import BrauerCounterexample.DecoratedThroughStringWithZeroBubble
import Lean.Elab.Command

open Lean in
run_cmd do
  let env ← getEnv
  let own (n : Name) : Bool :=
    n == ``DecoratedThroughStringWithZeroBubble ||
    n.toString.startsWith "ThroughStringWitness." ||
    n.toString.startsWith "_private.BrauerCounterexample.DecoratedThroughStringWithZeroBubble."
  let mut todo := #[``DecoratedThroughStringWithZeroBubble]
  let mut seen : Array Name := #[]
  let mut foreign : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.push n
    let some ci := env.find? n | throwError "Missing imported declaration {n}"
    for c in ci.type.getUsedConstants ++ ci.value!.getUsedConstants do
      if own c then
        todo := todo.push c
      else if !foreign.contains c then
        foreign := foreign.push c
  unless seen.size > 1 do throwError "Empty helper traversal"
  unless foreign.contains ``CyclicTokenClosure do throwError "Missing cyclic supplier"
  unless foreign.contains ``AllAlgebraAndBasisHypotheses do throwError "Missing algebra supplier"
  if foreign.contains ``AdmissibleUndottedBubbleVanishes then
    throwError "The vanishing-bubble endpoint is still a proof dependency"
  logInfo m!"OWN_DECLARATIONS_VISITED {seen.size}"
  logInfo m!"CYCLIC_SUPPLIER_PRESENT true"
  logInfo m!"ALGEBRA_SUPPLIER_PRESENT true"
  logInfo m!"ADMISSIBLE_ENDPOINT_USED false"
  for n in seen do logInfo m!"OWN {n}"
