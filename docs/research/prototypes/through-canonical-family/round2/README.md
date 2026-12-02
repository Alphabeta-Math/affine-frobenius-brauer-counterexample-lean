# Focused two-sided canonical-family repair

This is the same full accepted Through endpoint and the same actual source quotient, renderer, D set and certificates as round1. The old main and all native state remain untouched. Round1 timed out after entering the new family-equality proof, without a canonicalization or renderer result. It is retained unchanged in the parent directory.

The repaired local equality uses the existing, unmodified `native_word_empty` proof on **both** families and composes their value equalities through `[]`. The canonical family is named and its value is kept abstract; the type-only `representativeFamilyType` wrapper is explicitly unfolded before funext. This ensures no computation of the chosen constructor is required. There is no new endpoint assumption, model, renderer agreement, vanishing assertion or plan item.

Filesystem checkpoints distinguish canonical abstraction, wrapper reduction, funext, Subtype.ext, and final empty-word transitivity. `GeometryCanonicalOnlyDiagnostic.lean` preserves a separate minimal diagnostic if the full check still stalls before the family proof completes. The subsequent given/returned-family substitutions and reconstruction preserve the same actual render/set/full certificates, as described in the parent README. Brauer's separately measured `clear_value R` baseline remains unchanged.

`run_once.py` records one root-authorized blocking shared-slot check, timeout120s only after acquisition, pinned Lean4.36/mathlib65d, shared6GiB slice, and `-j1`. Source/kernel/recursive standard-three evidence requires a completed successful actual result. Pending or failed phase markers confer no native credit or full proof completion.
