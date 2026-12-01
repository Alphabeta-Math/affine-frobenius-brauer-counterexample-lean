# Full-conjecture registration prototype

This is an isolated statement-registration draft for independent and human review. It has not been submitted, accepted, or proved. Its required `main` placeholder must never supply a native proof or proof credit.

Candidate: `submission/checker/prototype/statements/arxiv-2403.09103.lean`. Reproduction generator: `submission/checker/prototype/generate_statement.py`. The generator reads the fifteen accepted endpoint translations and writes only inside the prototype directory. The exact source definitions read are retained in `prototype/accepted-endpoints-snapshot.json`.

## Target and scope

The statement is the positive original basis assertion, not its counterexample, a numerical trace statement, or a conditional cyclicity lemma. It exposes the top-level universe-polymorphic family `OMA.S_arxiv_2403_09103.Conjecture44`. This family quantifies over arbitrary universes for the field, algebra and two index types; all permitted field/algebra/Frobenius/trace/grading/involution data; full homogeneous bases of both involution eigenspaces; all natural boundaries; and the source's fixed representative choices. The registration theorem `main` explicitly selects `Conjecture44.{0,0,0,0}`. This is the foundational encoding distinction approved in `universe-scope-adjudication.md`: an eventual concrete Type-0 counterexample can refute that exact instance without a separate theorem transporting the example into every universe. Ordinary algebra and basis quantifiers remain universal.

`SymmetricInvolutiveFrobeniusData` and the entire actual `AffineFrobeniusBrauerPresentation` are copied from the accepted definitions, with only namespace qualification and explicit universe binders. The latter constructs typed raw diagram terms and the least compatible congruence containing the source equations, then constructs the actual quotient operations and proves their descent and defining relations. No representation, assumed cyclic trace, zero membership, faithfulness, or desired basis failure is a parameter. There is no bubble specialization. No native 4.36 artifact or third-party proof-library import appears in the draft.

The decorated-set construction copies the accepted definition's matching involutions, component-labelled normal tile words, endpoint tests, token/dot order, band placement, fixed `Multiset.toList` bubble ordering, multiplicities, source-quotient renderer and range interpretation. Only its final packaging changes: the source's fixed certified representative family is an explicit universally quantified input, rather than a constructed value requiring the native `existsBand` lemma.

## Why the representative parameter is legitimate

Original arXiv:2403.09103v2 pp. 19–20 defines normal Brauer diagrams by their geometry and fixes a complete set of representatives for the equivalence relation given by endpoint matchings. Definition 4.3 pp. 20–21 decorates those fixed representatives and places bubbles above caps and below cups. Such a representative choice is source input, not an extra algebraic hypothesis or a hypothetical category model. The prototype makes the choice explicit and certifies its geometry, including a band permitting arbitrary chains. It does not require a particular algorithm for making the choice.

The full existence and interpretation connection remains important: the native Step 4 `decoratedBrauerMatchingSet_existsBand` obligation supplies a certified representative for every matching, and the accepted native definition chooses one using it. The prototype neither assumes that lemma as an axiom nor attempts to hide its proof in a statement-only file. A proof that this parameterization realizes the same allowed source choices, including the elementary re-layering convention, should accompany independent statement review. It must not be replaced by an unsupported assertion that an empty type of choices is harmless.

The source expressly permits imposing a bubble order convention (Definition 4.3 p. 20). The copied `Multiset.toList` convention retains multiplicities and chooses one sign for each chain. It does not quotient morphisms by sign or restrict parity, labels, dot counts or the algebra.

## Precise connection to native canonical D

For fixed permitted data, bases and boundaries, let `N` be the accepted native `DecoratedBrauerMatchingSet` object. Its first projection `N.1` is a family of certified band representatives and is therefore a legitimate parameter of this prototype. Its second projection contains the actual renderer and image set. The accepted proof fields say that its renderer equals `evaluate N.1` on every decorated diagram and that set membership is exactly existence of a represented diagram. These fields yield

    nativeD = Set.range (evaluate N.1)

by set extensionality. Its definition value in fact selects that range directly. The prototype's `homOperations`, compatibility equations for vector operations, and `isBasis` predicate follow the accepted final endpoint's definitions. Consequently the positive prototype conjecture specializes at `N.1` to the native positive canonical-basis assertion. A port of the exact native zero witness can then negate the prototype's Type-0 instance. No every-universe reconstruction or comparison functor is required.

This connection has been described precisely, not yet submitted as a compiled proof. The native definitions/proofs must be rebuilt from source under the checker version when used in a disproof; importing their 4.36 compiled artifacts would be invalid. All source field/algebra/eigenbasis checks and actual zero membership remain required in that eventual proof.

## Linter and checker evidence

The unmodified saved official linter accepts the candidate under its intended `statements/arxiv-2403.09103.lean` path. The run uses an explicitly isolated minimal catalogue fixture containing this already known unformalized identifier, not a copied or modified official application catalogue. Therefore this is evidence of the file's static-policy compatibility, not an official registration decision. `prototype/lint-verdict.json` records the result. The full current checker still must run against the real upstream catalogue and pinned formal-conjectures workspace before any submission claim.

The candidate has Mathlib-only imports, exactly the required namespace, exactly one theorem named `main`, no other theorem/lemma declaration, complete definition bodies, and exactly the one permitted main-body placeholder. It uses only the linter-permitted numeric `maxHeartbeats ... in` setting. It contains no extra axiom, native decision shortcut, executable directive or custom notation. Diagnostic `#print axioms` commands are confined to the separate `prototype/Audit.lean`, which is not the registration candidate.

The candidate elaborated with Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, `-j1`, and `autoImplicit=false`/`relaxedAutoImplicit=false`, using the checker package's existing clean pinned cache. No upstream build or installation was run. `prototype/compile-attempt-2.log` and the actual `prototype/Statement.olean` retain this elaboration evidence. The first broad `import Mathlib` attempt was stopped at its individual 6 GiB memory cap; targeted imports reduced memory use. Early services used an individual cap rather than the project slice. The final successful diagnostic imports that exact resulting 4.33 artifact within the shared native project slice and compiler lock, after nonblocking busy-lock attempts yielded to native work. `prototype/axiom-audit-imported.log` records the successful recursive audit: all six inspected definitions use only `propext`, `Classical.choice`, `Quot.sound` (or a subset); `main` alone additionally uses the expected registration placeholder. This is not proof evidence.

Exact hashes, recursive definition audit results, resource commands and compatibility limits are recorded in the companion `submission-statement-evidence.json` and prototype receipt. The current clean-cache provenance was read from `docs/provenance/checker-clean-workspaces.json`; its earlier source-omission report describes missing archive source files, not modified Lean declarations. The independent checker workspace and its 4.33 dependencies remain separate from the native workspace.

## Remaining obligations

1. Independent/human source review of the full parameterized registration, including the representative/band convention and fixed chain-order interpretation.
2. Native completion of the exact presentation/D construction and concrete witness, followed by a checker-version source port and the explicit native-canonical specialization connection above.
3. The real official linter/checker run and the site's statement review. Static lint plus elaboration of a deliberately unproved positive conjecture establish neither a refutation proof nor acceptance.

No native state, plan, translation, registered proof, publication or pull request was changed by this prototype work.
