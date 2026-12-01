# Exact-checker compatibility evidence — helper only

`PresentedCore.lean` successfully compiled with **Lean 4.33.1** (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and **Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`**, matching the current LeftToSolve checker pins.

The only source adaptation from the checked Lean 4.36 prototype is:

```diff
-import Mathlib.Basic.Complex.Basic
+import Mathlib.Data.Complex.Basic
```

All four theorem statements, proof expressions, and the English proof method are unchanged. The generated `PresentedCore.olean` is an actual **4.33.1 artifact**, produced in isolated scratch directory `/tmp/brauer-quantum-route/checker433`; the Lean 4.36 artifact was never copied there or placed on the checker import path. All imports resolved through `submission/checker`'s own dependency caches. No upstream build was run.

The successful check used `lake env` from `submission/checker`, `-j1`, and shared compilation lock `/run/user/1000/leanworkflow-f8952ffa841e1be6.compile.lock`. `receipt.json` records the exact command, compiler version and environment, exact Mathlib source HEAD and manifest pin, source/artifact hashes, and direct imported source/cache hashes. `environment.json` records the resolved Lean binary and complete import path. The single compiler warning recommends `let` instead of `letI`; it does not affect the proof.

`compiler.log` retains the successful compiler output. `recursive-axioms.log` retains Lean's `#print axioms` reports, which recursively traverse declaration dependencies. Each of these four results reports only `propext`, `Classical.choice`, and `Quot.sound`:

- `CategoryTheory.RawMonoidal.cup_slide`;
- `CategoryTheory.RawMonoidal.bubble_cyclic`;
- `CategoryTheory.RawMonoidal.linearized_commutator_zero`;
- `CategoryTheory.RawMonoidal.commutator_zero_in_every_further_quotient`.

`attempt-1.log` records the expected missing-module error before the import-path adaptation; `source-adaptation.diff` records the complete one-line source change.

Source SHA256: `ff5cd30ec67bed3796ebc1d9365700c91b4ca05f28fe6385effc2669ab0f407d`.

Actual 4.33.1 olean SHA256: `c7abd15db546e41b7050b0ef0d413b201425c1748163034bc4317250888ecaab`.

## Scope and remaining connections

This confirms availability of the **source-presentation core technique under the official checker version**. The quotient has structural monoidal relations, cap-token slide, and the two snakes; cup-slide and cyclicity are derived. It is still a helper prototype, **not** the full affine Frobenius Brauer presentation or the complete S3 counterexample. Full token algebra/complex-linearity relations, full Brauer/affine relation ideals and their exact source comparison, actual S3 eigenspace bases, the Definition 4.3 image-set D(1,1) witness, and final conjecture negation remain separate native obligations, as detailed in the parent prototype README.

No native state, plan, translations, registered proof files, or proof credit were changed. This directory is compatibility research evidence only. Structural code attribution to Markus Himmel's Mathlib `Monoidal/Free/Basic.lean` and its Apache 2.0 license is retained in the source header; the present one-line compatibility adaptation does not change that provenance.
