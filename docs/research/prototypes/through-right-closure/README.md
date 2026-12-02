# Focused certified-closure opacity experiment

Hypothesis only until the exact bounded check completes. The source is a
read-only snapshot of the complete current native Through endpoint, with its
accepted endpoint type preserved. The sole clean proof edit is `clear_value R`
immediately after the local lets are introduced in `decorated_vertical`.
The value `b := R.1 0 a`, the subtype certificates carried by R, all geometry and
renderer proof steps, and the outer `evaluate_vertical` vanishing argument remain
unchanged. The tactic attempts to keep arbitrary certified closure data symbolic
while proving this private lemma, then applies that proof to the actual R value.
It adds no endpoint hypothesis, axiom, zero relation or representation assumption.

Both semantic `run_tac` proof constructors are retained. They create congrArg and
reflexivity proofs checked by the kernel; they are not debug markers. Consequently
this primary native prototype does not yet satisfy the upstream site's bans on
Meta/run_tac. The site route still needs the checked pure helper/actual bridge or
ordinary extracted proof terms with identical statements and methods.

`EndpointClearR.lean` is the clean focused candidate; `EndpointClearRDiagnostic.lean`
adds only pure filesystem checkpoints. `source.diff` records the sole intended
proof repair. `source-binding.json` binds the worker snapshot, current accepted
translation and exact native pins. `run_once.py` permits one root-authorized direct
native Lean120 check after Quantum's queued bridge has actually released, under
the shared6GiB slice/-j1 and a single blocking shared flock. The timeout starts
after lock acquisition. No worker/native state is changed, and no proof credit
follows from source preparation alone.
