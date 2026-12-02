import Lean
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Group.End
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Multiset.Basic
import BrauerCounterexample.AffineFrobeniusBrauerPresentation

/- DEVELOPMENT TOOL ONLY. Never import this module into proof support. -/
open Lean Elab Command

namespace RightSyntaxNormalizer

structure Edit where
  start : Nat
  stop : Nat
  text : String
  reason : String
  deriving ToJson

structure Expansion where
  tag : String
  kind : String
  macroDecl : String
  start : Option Nat
  stop : Option Nat
  deriving ToJson

structure Stats where
  counts : Array (String × Nat) := #[]
  kinds : Array (String × String) := #[]
  expansions : Array Expansion := #[]
  edits : Array Edit := #[]
  setup : Array String := #[]
  deriving ToJson

abbrev N := StateT Stats CommandElabM

def bytes (s : String) (a b : Nat) : String :=
  String.fromUTF8! (s.toUTF8.extract a b)

def owned (s : Syntax) : Option String :=
  if s.isOfKind `ident then none else
  match s.getArgs.toList with
  | [.atom _ "I"] => some "identity"
  | [_, .atom _ " ⊗ₛ ", _] => some "tensor"
  | [_, .atom _ "⊗ₛ", _] => some "tensor"
  | [_, .atom _ " ≫ₛ ", _] => some "stack"
  | [_, .atom _ "≫ₛ", _] => some "stack"
  | _ => none

def count (tag : String) (kind : Name) : N Unit := do
  modify fun s =>
    let n := ((s.counts.find? (·.1 == tag)).map (·.2)).getD 0
    let counts := s.counts.filter (·.1 != tag) |>.push (tag, n + 1)
    let pair := (tag, kind.toString)
    { s with counts, kinds := if s.kinds.contains pair then s.kinds else s.kinds.push pair }

partial def expandOwned (s : Syntax) : N Syntax := do
  let originalStart := s.getPos?.map (·.byteIdx)
  let originalStop := s.getTailPos?.map (·.byteIdx)
  let args ← s.getArgs.mapM expandOwned
  let s := s.setArgs args
  if let some tag := owned s then
    count tag s.getKind
    let env ← getEnv
    let result ← liftM (liftMacroM (expandMacroImpl? env s) : CommandElabM (Option (Name × Except Macro.Exception Syntax)))
    match result with
    | some (macroDecl, .ok result) =>
      modify fun st => { st with expansions := st.expansions.push (⟨tag, s.getKind.toString, macroDecl.toString,
          originalStart, originalStop⟩) }
      expandOwned result
    | _ => throwError "Owned notation failed actual macro expansion: {s.getKind}"
  else return s

/- The three macros intentionally capture the section variable `op`. Ordinary
   syntax pretty-printing decorates their hygienic identifier names with daggers.
   Reify only these known generated projection names as their original source
   identifiers; leave every operand identifier and all syntax grouping intact. -/
partial def reifyOwnedProjections (s : Syntax) : Syntax :=
  let s := s.setArgs (s.getArgs.map reifyOwnedProjections)
  if s.isIdent && s.getId.hasMacroScopes && [`op.identity, `op.tensor, `op.stack].contains s.getId.eraseMacroScopes then
    mkIdentFrom s s.getId.eraseMacroScopes
  else s

partial def findEdits (s : Syntax) : N Unit := do
  if (owned s).isSome then
    let some start := s.getPos? | throwError "Missing original notation start"
    let some stop := s.getTailPos? | throwError "Missing original notation end"
    let expanded ← expandOwned s
    let formatted ← liftM <| liftCoreM <| PrettyPrinter.ppTerm ⟨reifyOwnedProjections expanded⟩
    let text := "(" ++ formatted.pretty 100000 ++ ")"
    if text.contains '⊗' || text.contains '≫' || text.contains '✝' then
      throwError "Owned syntax survived pretty-printing: {text}"
    modify fun st => { st with edits := st.edits.push ⟨start.byteIdx, stop.byteIdx, text, "expanded actual owned notation macro"⟩ }
  else
    s.getArgs.forM findEdits

def addEdit (cmd : Syntax) (text reason : String) : N Unit := do
  let some start := cmd.getPos? | throwError "Missing command start"
  let some stop := cmd.getTailPos? | throwError "Missing command end"
  modify fun s => { s with edits := s.edits.push ⟨start.byteIdx, stop.byteIdx, text, reason⟩ }

def setupCommand (cmd : Syntax) : N Unit := do
  liftM <| elabCommand cmd
  let state ← liftM (get : CommandElabM Command.State)
  if state.messages.hasErrors then
    throwError "Original parser/scope setup command failed elaboration"

partial def loop (input : String) (ictx : Parser.InputContext)
    (ps : Parser.ModuleParserState) (msgs : MessageLog) (ownScope : Bool) : N Unit := do
  let scope ← getScope
  let env ← getEnv
  let pmctx : Parser.ParserModuleContext := { env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let (cmd, ps, msgs) := Parser.parseCommand ictx pmctx ps msgs
  if msgs.hasErrors then
    for m in msgs.toList do
      liftIO <| IO.eprintln (← m.toString)
    throwError "Source parse failed"
  unless Parser.isTerminalCommand cmd do
    let some first := cmd.getPos? | throwError "Missing command location"
    let some last := cmd.getTailPos? | throwError "Missing command tail"
    let raw := (bytes input first.byteIdx last.byteIdx).trimAscii.toString
    let isNotation := raw.startsWith "local notation" || raw.startsWith "local infix" ||
      raw.startsWith "set_option quotPrecheck"
    let setup := raw.startsWith "namespace " || raw == "section" || raw == "noncomputable section" || raw == "end" ||
      raw.startsWith "end " || raw.startsWith "open scoped " || raw == "open AffineFrobeniusBrauerPresentation" ||
      (ownScope && (raw.startsWith "variable {K A" || raw.startsWith "variable (op :"))
    if isNotation then
      setupCommand cmd
      addEdit cmd "" "removed original local notation and quotPrecheck wrapper"
    else if raw == "set_option maxHeartbeats 2000000" then
      addEdit cmd "" "removed global numeric option; localized on every declaration"
    else
      findEdits cmd
      if setup then
        setupCommand cmd
        modify fun s => { s with setup := s.setup.push raw }
      else if !(raw.startsWith "variable " || raw.startsWith "open ") then
        -- Every remaining source command is a declaration, possibly with include/option wrapper.
        -- Add only a numeric, declaration-local wrapper matching the original global option.
        modify fun s => { s with edits := s.edits.push (⟨first.byteIdx, first.byteIdx, "set_option maxHeartbeats 2000000 in\n", "localized original numeric option"⟩) }
    loop input ictx ps msgs ownScope

def run (inputFile outputFile editsFile : System.FilePath) (expectOwned : Bool := true) : CommandElabM Unit := do
  let input ← IO.FS.readFile inputFile
  let ictx := Parser.mkInputContext input inputFile.toString
  let (_, ps, msgs) ← Parser.parseHeader ictx
  let (_, stats) ← (loop input ictx ps msgs expectOwned).run {}
  if expectOwned then
    for tag in ["identity", "tensor", "stack"] do
      unless stats.counts.any (fun p => p.1 == tag && p.2 > 0) do
        throwError "Missing expected owned macro expansions for {tag}"
      unless (stats.kinds.filter (·.1 == tag)).size == 1 do
        throwError "Owned notation unexpectedly has multiple syntax kinds: {tag}"
  else
    unless stats.counts.isEmpty do
      throwError "Unexpected owned notation in zero-owned-macro support normalization"
  let edits := stats.edits.qsort fun a b =>
    a.start < b.start || (a.start == b.start && a.stop < b.stop)
  let mut cursor := 0
  let mut result := ""
  for e in edits do
    if e.start < cursor then throwError "Overlapping source edits at byte {e.start}"
    result := result ++ (bytes input cursor e.start) ++ e.text
    cursor := e.stop
  result := result ++ (bytes input cursor input.utf8ByteSize)
  IO.FS.writeFile outputFile result
  IO.FS.writeFile editsFile ((toJson { stats with edits }).pretty ++ "\n")
  logInfo m!"Normalized {inputFile}: {reprStr stats.counts}; source edits {edits.size}"

elab "#normalize_right " source:str " to " output:str " edits " editsPath:str : command => do
  run source.getString output.getString editsPath.getString

elab "#normalize_support " source:str " to " output:str " edits " editsPath:str : command => do
  run source.getString output.getString editsPath.getString false

end RightSyntaxNormalizer

/- Development-only audit command. Its implementation is imported, so it adds no
   diagnostic declaration to the source module whose constants it enumerates. -/
open Lean Elab Command in
elab "#audit_current_right" : command => do
  let env := (← getEnv).setExporting false
  let names := env.constants.toList.filterMap fun (n, _) =>
    if (env.getModuleIdxFor? n).isNone then some n else none
  let names := names.toArray.qsort Name.quickLt
  unless names.contains `RightTokenClosure && names.contains `RightTokenClosure_sourceRelations do
    throwError "Normalized current-module endpoints missing"
  let mut results : Array Json := #[]
  for n in names do
    let axioms ← collectAxioms n
    for a in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Forbidden recursive axiom {a} in {n}"
    results := results.push <| Json.mkObj [("declaration", toJson n.toString),
      ("private", toJson ((privateToUserName? n).isSome)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"AUDIT {n}: {axioms}"
  let publicData ← [`RightTokenClosure_sourceRelations, `RightTokenClosure].toArray.mapM fun n => do
    let some info := env.find? n | throwError "Endpoint vanished: {n}"
    pure <| Json.mkObj [("declaration", toJson n.toString),
      ("level_params", toJson (info.levelParams.map Name.toString)),
      ("type_expr", toJson (reprStr info.type)),
      ("value_expr", toJson (info.value? (allowOpaque := true) |>.map reprStr))]
  IO.FS.writeFile "docs/recursive-axioms-no-export.json" ((Json.mkObj [
    ("module", toJson env.mainModule.toString),
    ("declaration_count", toJson names.size),
    ("scope", toJson "all current-module constants; audit implementation imported separately"),
    ("public_types_and_values", toJson publicData),
    ("allowed_axioms", toJson (["propext", "Classical.choice", "Quot.sound"] : List String)),
    ("declarations", toJson results)]).pretty ++ "\n")
