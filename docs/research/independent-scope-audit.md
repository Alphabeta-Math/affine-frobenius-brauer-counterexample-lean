# Independent source and submission scope audit

Audit date: 2 December 2026. Scope: mathematical target fidelity and read-only review of LeftToSolve policy. No native workflow state, submission, review acceptance, or credit status was changed. At this audit's first writing the English manuscript directory existed but contained no manuscript; the manuscript-specific review therefore remains pending.

## Mathematical disposition

The counterexample refutes the full printed Conjecture 4.4 of [arXiv:2403.09103v2](https://arxiv.org/pdf/2403.09103v2), interpreted with the arbitrary fixed eigenspace bases actually specified immediately before Definition 4.3. No source-level obstruction was found. It proves neither a corrected cocenter basis theorem nor an essential application of parabolic Mackey decomposition.

The independently checked source is the v2 PDF, dated 18 September 2025. Printed and PDF page numbers agree. The abstract page lists v2 as the latest version. The relevant graphical relations on pp. 8–9 and Definition 4.3 on p. 20 were visually inspected, rather than inferred only from extracted text. An earlier complete independent evaluation is retained in `evidence/source-review/brauer-independent-evaluation.md`.

| Fidelity issue | Exact source and independent check |
|---|---|
| Ground field and algebra | §2.1, p. 3; Definitions 2.1–2.2, pp. 4–5. The field may be C. A must be finite dimensional, associative, unital, and have an even nondegenerate supersymmetric trace and compatible even linear anti-involution. Purely even C[S3] satisfies these conditions. |
| Involution convention | Definition 2.2, p. 5. Inversion of group basis elements is extended C-linearly, preserving coefficients; it is not conjugate-linear. It reverses products, squares to identity, and preserves the identity coefficient. |
| Finite group trace | The coefficient of the identity defines the trace. For group basis elements g,h, tr(gh) is 1 exactly when h=g^{-1}; this proves symmetry and gives the nondegenerate dual basis. All parity conditions are automatic in the purely even grading. Finite group algebras are also expressly listed in Examples 2.3, p. 5. |
| Arbitrary fixed basis | The paragraph before Definition 4.3, p. 20, fixes homogeneous bases of the actual eigenspaces in A. It imposes no cocenter quotient, positivity, group-basis restriction, or exclusion of commutators. The conjecture is formulated after this arbitrary choice; it does not assert existence of a specially selected basis. |
| Explicit allowed basis | With t=(12), u=(23), v=(13), c=(123), choose B1={e,t-u,u,v,c+c^{-1}} and Bminus={c-c^{-1}}. Inversion fixes e,t,u,v and swaps c,c^{-1}. The change from the six group basis vectors is invertible over C; all vectors are even. These are genuine eigenspace bases. |
| Token multiplication order | The third relation of (3.2), p. 8, has b below a and product ab. With categorical composition written right to left, T_a composed with T_b equals T_ab. No reversal may be silently introduced in the Lean transcription. |
| Internal zero | Relations (3.2), p. 8, and (3.4), p. 9, slide a token across cap and cup with involution. Relation (3.12), p. 11, commutes each token with the affine dot. The equation below proves the zero in the presented source category; a representation killing it would not suffice. |
| Dot parity and placement | Definition 3.7, p. 11: the affine dot is even. Definition 4.3, p. 20: the displayed bubble has its dots above the right-branch token. beta_2 below has precisely that order. Token-dot commutation also permits the needed order change. |
| Dot count | Beginning §4 and Lemmas 4.1–4.2, pp. 18–19, explicitly discuss n=0. Definition 4.3 allows n even with a in B1. The witness uses n=2, so even a different convention about whether N includes zero would not affect it. |
| Bubble evaluations | Relation (3.3), p. 8, is an additional relation only in the separately named specialized quotient B(A,*,d); Definition 3.7, p. 11, similarly distinguishes AB(A,*,d). Conjecture 4.4 concerns unspecialized AB(A,*). No scalar bubble evaluation is needed or assumed in the argument. |
| Actual set of morphisms | Definition 4.3, p. 20, defines D as a set of morphisms, rather than a freely indexed family of drawings. Merely exhibiting two drawings with the same morphism could fail to refute such a set-based claim because duplicates collapse. The difference-basis witness instead puts the actual zero morphism in the set, which refutes linear independence even after duplicate collapse. |
| Positive endpoint count | Take r=s=1. The unique matching has a straight representative, which receives its mandatory token e in B1 and zero dots. Add the single bubble beta_2(t-u) on its right. All endpoint/token placement conditions hold, and conditions concerning cups or caps in the underlying diagram are vacuous. Thus the witness does not depend on the r=s=0 case. |
| Full negative conclusion | Conjecture 4.4, p. 21, claims the proposed set is a basis for every r,s under the preceding general algebra and basis choices. One permitted algebra, basis choice, and r=s=1 with zero in the proposed set negate that claim. This does not assert that every basis choice fails, or that a corrected theorem is proved. |

## Direct internal calculation

Let eta and epsilon denote the source cup and cap, x the affine dot, and T_a a token. Write composition right to left, and define

    beta_n(a) = epsilon (id tensor (x^n T_a)) eta.

For purely even A, (3.2), (3.4), and (3.12) give

    (id tensor T_b) eta = (T_(b*) tensor id) eta,
    epsilon (T_(b*) tensor id) = epsilon (id tensor T_b),
    T_a T_b = T_(ab),
    T_b x = x T_b.

Consequently

    beta_n(ab)
      = epsilon (id tensor x^n T_a T_b) eta
      = epsilon (id tensor x^n T_a) (T_(b*) tensor id) eta
      = epsilon (T_(b*) tensor id) (id tensor x^n T_a) eta
      = epsilon (id tensor T_b x^n T_a) eta
      = epsilon (id tensor x^n T_b T_a) eta
      = beta_n(ba).

Interchange has no sign because all morphisms involved are even. Token linearity therefore gives beta_n([a,b])=0. In C[S3], ctc^{-1}=u and

    t-u = [tc^{-1},c].

It follows that the admissible beta_2(t-u) is internally zero. Its tensor product with the straight e-token diagram is zero by bilinearity of tensor product and belongs to the source's D(1,1). A set containing zero cannot be a vector-space basis.

## What the Lean endpoint must certify

The preceding argument gives a complete English refutation. For a claim that Lean proves the full printed refutation, the formal dependency chain must also connect these steps to the source objects:

1. The concrete C[S3] algebra, trace, linear anti-involution, and chosen eigenspace bases satisfy the source hypotheses.
2. The category used is the category presented by the source generators and relations, or an independently checked equivalent. It is insufficient merely to pick a representation or quotient where the bubble vanishes.
3. The four local relations above hold in that category, with the specified composition order and dot position.
4. The source Definition 4.3 set of morphisms contains the decorated (1,1) witness, and its represented morphism is zero.
5. This non-basis conclusion negates the original conjecture's quantifiers, rather than only an unrelated scalar trace or an indexed family of labels.

An abstract theorem deriving beta([a,b])=0 from the four local relations is a useful valid lemma. Standing alone, it is not a Lean formalization of the full negative conclusion. Likewise, replacing the source's universal statement by its C[S3] special case is mathematically sufficient as a witness in a proof but is not a faithful registration of the original full conjecture.

The owner's eligible finite linear group-dot syntax has a concrete specialization here: for the trivial source subgroup in S3, every supported group element is eligible, so t-u is an allowed finite linear label. The owner repository also contains cup/cap dot slides. These observations explain the connection; they do not establish a faithful functor between the two complete diagram categories. The target's own relations already prove the required cyclic identity. No parabolic decomposition result is used.

## LeftToSolve: current read-only findings

Checked on 2 December 2026:

- [Official problem API](https://lefttosolve.com/api/problems/arxiv-2403.09103): `category` and `kind` are `unformalized`; Lean/module/declaration fields are empty; `solution` is null. The listed text is abstract-level metadata, not an already registered version of Conjecture 4.4. A fresh read is saved outside this repository at `/tmp/lts-next-problem-20261202/brauer-detail-current.json`.
- [Official target brief](https://lefttosolve.com/p/arxiv-2403.09103/agent.txt): the target needs a first faithful statement in `statements/arxiv-2403.09103.lean`. The generated timestamp was 2026-12-01T18:56Z. The brief requires source quantifiers, ranges, conventions and complete definitions; the one admitted `sorry` is the body of `main`, pending translation review. Current copy: `/tmp/lts-next-problem-20261202/brauer-agent-current.txt`.
- [Official protocol](https://lefttosolve.com/join.txt), FORMALIZE and checker sections: it supports a separate `OMA.disproof` theorem proving the negation of the pinned registered target. A statement is reviewed by a person. The standard proof axiom boundary is `propext`, `Classical.choice`, `Quot.sound`; `sorry`, added axioms and `native_decide` are forbidden in a proof.
- [Current reference client](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/oma.sh), lines 250–255, 364–410: the December batching path can carry a statement and its own dependent proof in the same batch, ordering statements before proofs. A statement sent in an earlier batch still holds its dependent proof until the prerequisite lands. This is a material update to older one-file/always-wait language elsewhere; do not claim that every statement and proof must be separate PRs under the current client.
- [Current linter](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/lint.py), lines 374–388 and 457–473: statement files import Mathlib only, contain exactly one main theorem with exactly one `sorry`, and contain no other theorem/lemma declaration. Proofs start with the required pinned-target import and may add Mathlib imports. A helper theorem file from the standalone repository cannot simply be imported through this standard path.
- [Current checker](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/check.sh), lines 43–47, 88–113, 165–195: it checks the exact formal-conjectures commit, stages approved statement/reduction libraries, compiles the target, and audits the proof's axioms. It does not automatically trust an independently published custom Lean library.
- The problem API and checker pin formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its [pinned lake-manifest.json](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lake-manifest.json) pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. The local manuscript project may have a different toolchain; local compilation alone does not verify compatibility with the site checker.
- [Review policy](https://lefttosolve.com/review), opening paragraph and review procedure: Lean acceptance is distinct from confirmation that the formal statement matches the source and the result was previously unknown. Community confirmation and maintainer sign-off govern listing a result as a solved open problem. One cannot independently review one's own submitted result for that purpose.
- [Credit policy](https://lefttosolve.com/solved), opening policy and category descriptions: formalizing an already known result is distinct from a new mathematical result. A local English refutation, its local Lean formalization, acceptance of a registered statement, official checker acceptance of a refutation, and recognition as a newly solved research problem are separate statuses. None of the latter statuses has been achieved by this read-only audit.

Thus the official site provides a faithful statement-plus-refutation route within its pinned-library rules. Whether it accepts this particular full category presentation and translation is a review outcome, not something the read-only policy inspection can guarantee. The closed PR 144715 addressing a different Lemma 2.5 claim is not evidence that Conjecture 4.4 was settled.

## Review status

Source-level counterexample: accepted by this independent mathematical audit. Manuscript-specific review and compiled Lean endpoint fidelity: pending their availability. This document grants no native workflow acceptance or external-site status.
