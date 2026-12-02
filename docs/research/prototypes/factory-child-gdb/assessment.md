# Single child-GDB sample (diagnostic only)

The unchanged frozen factory source SHA28210b551733514d0c6e024cc860a82c4b27624250af4de416a1ab1e2201cebb was launched as GDB's own Lean4.36 child, under the shared lock and180s hard bound. The source and support hashes were checked; no native worker or state was changed. After its concrete-assigned marker, the timer interrupted the inferior. Total48.98wall/45.90CPU seconds; its only inferior PID427431 was killed and confirmed gone. No proof, AX, native or official credit is claimed.

The selected highestCPU worker was GDB thread4/LWP427437, approximately44.98CPU seconds. Its top20 frames show `lean::get_app_fn`, `lean::instantiate_delayed_fn::visit_app`, `visit_nonmvar_app` and `visit` in libleanshared.so, recursively. All thread backtraces are in `gdb.log`. This records a delayed-metavariable-substitution traversal at the sampled instant. The top20 do not reveal the outer caller, so it does not by itself distinguish kernel conversion, elaboration finalization or an enclosing analysis pass. It is not evidence of a mathematical defect.

Root subsequently reported that the live native author had fixed the specific argument16 vanishing-predicate alignment and target conversion. The sample predates that fix and must not be used to judge the new native proof. No additional profile/compile is queued.
