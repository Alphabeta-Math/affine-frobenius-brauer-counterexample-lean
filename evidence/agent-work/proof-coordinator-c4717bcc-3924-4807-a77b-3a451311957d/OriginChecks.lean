import Lean
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Data.Quot
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.LinearAlgebra.Span.Defs
open Lean Elab Command
run_cmd
  let env ← getEnv
  for decl in [`Module.Finite.of_basis, `Module.ofMinimalAxioms, `AddGroup.ofRightAxioms,
      `LinearEquiv.ofBijective, `Quotient.sound, `Quotient.exact, `Quotient.out_eq,
      `List.count_eq_count_filter_add, `Submodule.subset_span] do
    match env.getModuleIdxFor? decl with
    | some i => logInfo m!"{decl} — {env.header.moduleNames[i.toNat]!}"
    | none => logInfo m!"{decl} unavailable"
