# Right closure syntax normalization — development tool only

The verified native Right source contains these three local notations at lines 39–42:

```lean
local notation "I" => op.identity
set_option quotPrecheck false in
local notation:75 x:76 " ⊗ₛ " y:75 => without_expected_type (op.tensor x y)
local infixr:60 " ≫ₛ " => op.stack
```

The official linter forbids their declarations and the nonnumeric `quotPrecheck` setting. This is a syntax packaging obstruction, not a missing categorical law. Consume the checker-version port only after its successful compile/audit is recorded; retain that source hash as the immutable input.

Recommended minimal transformation:

1. Use a trusted **development-only** Lean 4.33 parser utility with the same port imports. Parse and elaborate the original commands in order in an isolated environment, so namespace/section state and the three local syntax registrations are exactly those of the verified source. No native worker/source is altered.
2. In that parser environment, obtain the syntax kinds for the local `I`, `x ⊗ₛ y`, and `x ≫ₛ y` terms. Whitelist those exact three notation-node kinds and token shapes. Do not expand other Mathlib notation, tactics, or command macros.
3. Recursively traverse each command's syntax, including theorem statements and tactic syntax. Expand only those nodes by their actual macro expansion: `op.identity`; `without_expected_type (op.tensor x y)`; and `op.stack x y`. The parsed child trees already contain the correct 75/76 and right-associative 60 grouping. Preserve `without_expected_type`: dropping it is not the same elaboration behavior.
4. Pretty-print **command syntax**, not elaborated expressions. This retains the proof scripts and avoids expression delaboration resugaring the original notation. Parentheses come from the syntax tree, so hundreds of infix occurrences require no manual precedence choices.
5. Process the original notation commands for input parsing but omit them and their `quotPrecheck` wrapper from output. Record expansion counts, node kinds/source positions, command removals, source hashes and the complete diff. The development utility may use Lean parser/macro APIs; none of that tool, its `Lean` imports, `IO`, custom elaboration or syntax declarations is submitted.
6. Reject any residual owned notation nodes/tokens in output code, then run the unmodified official linter. Recompile and recursively audit the transformed complete module at the checker pins. Check its registered endpoint type/value binding and all helpers against the unchanged proof method before flattening it into final support.

`flatten_verified.py` deliberately refuses unexpanded custom syntax. There is no regex fallback, no assumed `EvenDiagramLaws` replacing their actual construction, and no provisional final disproof. This task implemented only the action plan and guard, not the parser utility or a syntax-normalization compile.
