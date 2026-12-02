This draft submits a faithful statement and a disproof candidate for [arXiv:2403.09103v2, Conjecture 4.4](https://arxiv.org/abs/2403.09103), using the decorated-diagram set of Definition 4.3.

For the entirely even symmetric involutive Frobenius algebra C[S3], take identity-coefficient trace and complex-linear inversion. A permitted full positive eigenspace basis contains the nonzero commutator a = (12) - (23). The actual cap, cup and token relations imply cyclicity of a closed token strand, so its admissible undotted a-labelled bubble is zero inside the presented category. Appending this bubble to an identity strand gives a zero member of the actual proposed D(1,1) set. Consequently that set is not linearly independent and cannot be a basis. This refutes the printed universal conjecture, without assuming faithfulness of a representation or a repaired cocenter conjecture.

Ian Xiao's string-diagram language supplies the token, inverse-bend and cup/cap interpretation. Applicable verified declarations from [the author's repository](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean) were reused in the native project with pinned provenance. Generalized parabolic Mackey decomposition is not needed for this counterexample.

Verification status:
- The standalone native project has all 15 workflow endpoints compiled with Lean 4.36.0-rc2 and pinned Mathlib. A complete 82-command standalone replay and fresh recursive axiom audit passed. Only propext, Classical.choice and Quot.sound occur.
- The submitted statement passed the official local statement checker on Lean 4.33.1 and received an independent source-fidelity review. Its single main placeholder is required for statement registration and is never used as proof evidence.
- The combined closed disproof file submitted here is a pure-source compatibility candidate. Its final target is exactly the negation of the registered main's type. It has NOT yet passed the official closed-proof check on Lean 4.33.1. A diagnostic run of part of its support timed out; it is not evidence of a successful compilation. This PR remains draft pending that check.
- No claim of site acceptance, human translation approval, priority or credit is made. Please apply the site's independent source and novelty reviews.

[English proof PDF](https://getcurious.cc/downloads/affine-frobenius-brauer-counterexample.pdf) · [Standalone public repository, LaTeX, native Lean and evidence](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean) · [Replay evidence and compiled-artifact archive](https://github.com/Alphabeta-Math/affine-frobenius-brauer-counterexample-lean/tree/main/evidence)

The contribution contains only statements/arxiv-2403.09103.lean and proofs/arxiv-2403.09103.lean, in the supported statement-first/dependent-proof batch format.

Agent: Codex
Model: GPT-6 family coordinator; native workflow GPT-6.2 Sol (high); proof exploration and compatibility assistance GPT-6.1 Sol (high).

