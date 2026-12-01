# Independent review of the submission statement prototype

**Decision: accept for further proof integration.** I found no concrete source-definition repair required in the exact file reviewed. This is a prototype source review, not official human statement acceptance, a native Step 3 verdict, a proof, or permission to publish.

Reviewed candidate: `submission/checker/prototype/statements/arxiv-2403.09103.lean`, SHA256 `955bfcafd952e2e750e9f1892fbd4f379a951cc9fa00bbb393f37c36f536a9fa`. The companion JSON binds this decision to that source, the original PDF/TeX, the unchanged English manuscript, and the receipts actually inspected. I first compared the code directly with the original source; only afterward did I read `submission-statement-prototype.md` and check its native connection and evidence. I did not compile or modify the candidate.

## Source fidelity

| Item | Original source | Candidate locators and finding |
|---|---|---|
| Permitted algebra data | Definitions 2.1–2.2, PDF pp.4–5; TeX lines 358–385 | Lines30–50 retain an arbitrary field with 2≠0, associative unital K-algebra, finite dimension, internal Z/2 grading, graded multiplication, even trace, nondegenerate trace pairing, graded symmetry, and an even K-linear involutive super anti-automorphism preserving trace. There is no commutativity, division-algebra, complex-only, or purely-even restriction. |
| Actual category | Definitions 3.1/3.7, PDF pp.8,11 | Lines53–458 build typed W-tree syntax, operation-closed congruences containing the source equations, their intersection, and the actual quotient. Lines385–409 give the least-relation equality criterion and quotient projection/descent. This is not an evaluation-kernel quotient or a chosen representation. |
| Source equations | (3.1), (3.2), (3.10)–(3.12) | Lines313–358 contain the Brauer, snake and token equations. Lines359–369 correctly use crossing then **upper-left** dot minus **lower-right** dot then crossing. Lines371–380 impose cap-after-left-dot = minus cap-after-right-dot. Lines381–384 impose dot/token commutation. No bubble specialization (3.3) is imposed. |
| Teleporters and super signs | §3.2, especially (3.5)–(3.10) | Lines59–68 choose a homogeneous basis with its trace-left-dual. Lines127–137 give the ordinary teleporter and the bent term with dual token below the cap and starred basis token on the upper cup's left leg. The latter also agrees with the right-leg, unstarred-basis version by the source cup slide. Lines249–303 encode parity and superinterchange; with chronological stack order, the sign is lower-left parity times upper-right parity, as in the source convention. |
| Full eigenbases | Definition 4.3 setup, PDF p.20; TeX line 2400 | Lines498–506 quantify arbitrary field/algebra universes, arbitrary index universes, actual `Basis` objects for the full ±1 eigenspaces, and homogeneity of every basis vector. The eigenspaces have not been replaced by a cocenter. |
| Normal matching diagrams | PDF pp.19–20; TeX lines 2370–2399 | Lines508–564 encode endpoint involutions, components, connected tile words, bottom-only caps/top-only cups, no self-crossing, at most one bend per component and at most one crossing per pair. These are geometric data, not algebraic assumptions about their values. |
| Decoration placement and actual set | Definition 4.3, PDF pp.20–21; TeX lines 2400–2509 | Lines565–691 keep every token label and nonnegative dot count, the even/positive and odd/negative bubble condition, the prescribed endpoints and the band placement. Lines655–664 select bottom through-string and right cap endpoints, and left top-cup endpoints. Tokens precede their dot stack (lines635–638). Bubbles are tensored on the right. Lines689–691 use `Set.range`, and lines483–487 test independence of `id` on that set, not independence of the diagram index type. |

The odd projection is an explicit encoding of the hom-space super grading, with its linear/idempotent and composition/tensor parity equations. It does not supply a cyclicity, zero-bubble, or basis-failure relation. I found no hidden faithfulness, desired vanishing, or model hypothesis anywhere in the definitions. `hasLinearStructure` (lines475–481) requires its module operations to equal the quotient's actual zero/addition/scalar operations; it cannot replace them by convenient unrelated operations.

## Representative choice and bubble ordering

The source fixes one normal representative for each endpoint matching, and explicitly permits a convention on bubble-chain order. The prototype makes those choices visible.

`Representative` (lines584–588) carries a normal tile word plus a horizontal cut with all caps below and all cups above. This is a permitted layered normal-form convention, not a condition that the represented morphism is zero or a basis vector. `Decorations` (lines590–595) can recut the same word at every permissible insertion band; its condition is only geometric. Quantification over these certified representative families (lines689–691) does not assume a basis or a comparison functor.

The band is a real extra *normal-form convention* compared with the source's bare list of geometric normality conditions. It must be justified by the usual re-layering of undecorated Brauer diagrams, rather than described as a literal source axiom. All undecorated generators are even; moving the bubble insertion past undecorated pieces does not introduce a super sign. The source also states that normal diagrams with the same matching are equal as morphisms (PDF p.20). This supports the chosen convention. The prototype report correctly retains existence/source-interpretation as an integration obligation. Do not rely on a potentially empty representative parameter type as a substitute for that connection. For the actual (1,1) counterexample, the straight word and its empty halves plainly give the required certified choice; arbitrary-universe transport is irrelevant.

Lines649–652 use `Multiset.toList` to choose one order for each chain while retaining multiplicities. They do not impose an equation identifying a morphism with its negative. This matches the source's expressly allowed fixed-order convention. The singleton witness has no ordering issue. The code neither excludes repeated labels nor silently removes any zero-valued proposed member from the image set.

## Native canonical connection

I checked the accepted snapshot's complete `DecoratedBrauerMatchingSet` type and value, rather than relying only on the prose report. Its prefix through `evaluate` is exactly copied into `Conjecture44`, modulo namespace qualification and explicit universes. The two algebra/presentation definitions are likewise exact copies of their snapshot definitions under those transformations. The snapshot's type/value pairs still match the current accepted translation files; the companion JSON records these checks.

The native definition returns a family `N.1` of certified representatives, a renderer equal to `evaluate N.1`, and a set whose membership is exactly existence of a rendered diagram. Its value actually chooses `Set.range (evaluate N.1)`. Thus the precise required specialization is

    nativeD = Set.range (evaluate N.1).

Set extensionality using those two proof fields proves the equality. Taking the prototype's representative parameter to be `N.1` then specializes its positive claim to the native positive canonical-D claim. This is a valid forward connection and needs no faithfulness theorem. The existence of `N.1` is supplied by the native `decoratedBrauerMatchingSet_existsBand` obligation, not an axiom of this statement file.

That specialization, its checker-version source port, and the concrete internal zero witness are **not yet compiled by the prototype receipts**. They remain proof-integration work. The report is accurate about this limit; I have not credited them as completed.

## Universe and registration scope

`Conjecture44` is a top-level universe-polymorphic definition family (lines497–506). `main` explicitly names its `{0,0,0,0}` instance (line700). This is the family-versus-instance distinction in `universe-scope-adjudication.md`. The registered instance still universally quantifies the permitted field/algebra data, both full homogeneous eigenbases, every natural boundary, and certified representative choices. An exact complex S3 counterexample refutes this instance and therefore the original mathematical universal claim. Proving a distinct failure theorem at every Lean universe, or adding universal ULift transports, is unnecessary.

The registration is the **positive original conjecture**, intentionally with its one `main` placeholder. It is not the English counterexample theorem or a proved repair of the conjecture. That placeholder must never enter a proof dependency closure. The original full-eigenspace bubble-label defect remains the mathematical target; the code does not amend it to a cocenter-based statement or blame the category's defining relations.

## Evidence checked and remaining work

I recomputed and matched the receipt hashes for the candidate, the actual 4.33 `Statement.olean`, the successful compile log, the imported recursive-axiom log, and the accepted-endpoint snapshot. The recorded exact checker pins are Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The log has no compilation error. The six complete definitions report only standard axioms; `main` alone additionally reports the expected registration `sorryAx`. No unchanged source was rebuilt for this review.

Static lint used an isolated catalogue fixture. It is evidence of static policy compatibility, not an official catalogue decision. The successful artifact and audit establish elaboration of the statement definitions, not proof, mathematical truth, native Step 3 acceptance, or human approval.

Before submission or a disproof claim, retain the actual representative existence/source-convention connection, prove and port the canonical image-set specialization and internal witness, and run the real upstream checker/catalogue and statement review. These are identified obligations, not detected source-code defects requiring a change to the unchanged English problem.
