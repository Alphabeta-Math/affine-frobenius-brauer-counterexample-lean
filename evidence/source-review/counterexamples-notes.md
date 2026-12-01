# Skeptical candidate review

**Best finding: arXiv:2403.09103 has a concrete full refutation route, already
visible in the published v2 basis conjecture.** This is a disproof of its stated
universal basis claim, not a proof of an amended cocenter-based conjecture.
I do not endorse a complete positive proof for either candidate.

## 1. Affine Frobenius Brauer basis conjecture

### Exact/latest source and status

Original: Samchuck-Schnarch, arXiv:2403.09103v1 (14 March 2024), Conjecture 4.2,
PDF p.17; the basis definition is on p.16. Latest arXiv is v2 (18 September
2025), the published version, DOI 10.1080/00927872.2025.2522901, Communications
in Algebra 54 (2026), 226–248. Its expanded/corrected Section 4 still states
Conjecture 4.4, PDF p.21. Definitions 2.1–2.2 allow arbitrary finite-dimensional
symmetric involutive Frobenius superalgebras over fields of characteristic
not two, with even trace. There is no commutativity restriction on A.

I downloaded both PDFs, extracted their text and visually inspected v2 pp.8,
9 and20. V2 p.20 fixes homogeneous bases B_+ and B_- of the +1 and -1
involution eigenspaces in A itself, not its cocenter. Definition4.3 admits a
bubble with n even dots and any label in B_+; in particular n=0 is permitted.
Conjecture4.4 asserts that the resulting set of morphisms is a basis for every
(r,s). No exclusion of zero-valued bubbles or commutator labels is present.

Current live catalogue read: unformalized, solution:null, steps:[], no formal
statement. Snapshot: `sources/catalogue-2403.09103-current.json`.
A GitHub search found PR144715, closed/unmerged. Its proposed statement is
Lemma2.5 on trace pairings and involution, not the basis conjecture, and it
contains a sorry. Its closure was administrative. It is not a resolution of
the target and no accepted basis-proof record was found.

### Complete internal counterexample

Take k=C and A=C[S_3], entirely even. Let star be the C-LINEAR map g↦g^-1
(not conjugate-linear), and tau be coefficient at the identity. This meets
all hypotheses:

* A is finite-dimensional and unital (dimension6).
* tau(g h^-1)=delta_(g,h), so the trace pairing is nondegenerate.
* tau(ab)=tau(ba), and tau(a*)=tau(a).
* (ab)*=b*a*, star²=id, and everything is even.

Put t=(12), u=(23), v=(13), h=(123), and a=t-u. Valid homogeneous eigenbases
are

    B_+ = {1, u, v, a, h+h^-1},
    B_- = {h-h^-1}.

In the ordinary group basis the six columns have full rank6 (determinant up
to sign2), so these are genuine eigenbases, not dependent labels.

Write theta_b for the token endomorphism and eta,epsilon for the cup/cap.
All tokens here are even. The source's defining relation (3.2), v2 p.8,
provides linear multiplicative tokens and cap duality. The cup duality is
Lemma3.2, relation(3.4), v2 p.9. Define a left-token closure

    B(b)=epsilon ∘ (theta_b tensor 1) ∘ eta.

Those INTERNAL presentation relations give, for every x,y in A,

    B(xy)
      = epsilon (theta_x theta_y tensor 1) eta
      = epsilon (theta_y tensor theta_(x*)) eta
      = epsilon (theta_y theta_x tensor 1) eta
      = B(yx).

The middle steps are exactly cap token-duality, interchange of even tokens
on distinct legs, and cup token-duality. Thus this identity is proved in the
presented category itself; it is NOT inferred from a possibly nonfaithful
incarnation functor. The right-token bubble drawn in Definition4.3 agrees
with this closure for a*=a, by the same cup/cap slide.

Now choose x=t h^-1 and y=h. Then xy=t and yx=h t h^-1=u, so

    a=xy-yx !=0,     B(a)=B(xy)-B(yx)=0.

The zero-dot a-bubble is an admissible bubble because a is a basis vector
of B_+ and zero is even. Therefore it is an element of the conjectured basis
D^(bullet,circle)(0,0), but equals zero. A set containing zero is not a basis.
This also gives a POSITIVE-BOUNDARY counterexample: in D^(bullet,circle)(1,1)
take the identity through-strand, decorated with the allowed token1 and
zero dots, and put the admissible a-bubble to its right. That morphism is
zero. Thus the obstruction is not confined to an empty-object edge case.
The same choice of A and basis B_A=B_+ union B_- refutes the original v1
Conjecture4.2, taking cup/cap parity sigma=0.

This is structural: closed token traces factor through A/[A,A] (and the
supercocenter in the general setting), whereas the printed bubble indexing
uses the full star eigenspaces of A. An amended basis theorem would need
appropriate closed-label quotient data. Its truth/faithfulness remains a
separate problem; the refutation does not solve that amended problem.

Exact finite-algebra checks (all group products, trace duality, involution,
eigenbasis ranks and the displayed commutator) passed in
`s3-counterexample-check.py`; output JSON/log accompany it. These computations
support the explicit algebra choice, not the category-level proof: the latter
is the cup/cap calculation just given.

### Latest related work checked

Barbier–Schelstraete, arXiv:2609.25159 (September2026), *Monoidal Gröbner
systems and categories of affine Brauer type*, proves rewriting criteria and
basis theorems for categories with the affine Brauer hom-basis. I downloaded
its full PDF and read the introduction/main-result descriptions; full-text
search finds no “Frobenius”, “Samchuck”, or “2403.09103”. Its reported examples
are affine Brauer, nil-Brauer and affine VW, not general Frobenius-token
categories. It supplies no located correction or resolution of the issue
above. This is a bounded source/status check, not a claim of exhaustive
worldwide novelty. No prior refutation was found by the exact-term searches.

### What the owner's theory actually contributes

This example uses an ACTUAL finite group algebra, not an analogy with one.
For induction from1 to S_3 every group element is an eligible regular-strand
dot; the owner's finite linear labels include the exact two-term label a.
Its dot-composition, inverse-bend/cup-cap slides and straightening organize
the closed-label conjugacy cancellation. That is the relevant portion of the
owner's bimodule language.

However the universal zero above must still be derived from the BRAUER
presentation, as done explicitly. A single group-bimodule evaluation being
zero would not establish it. No faithfulness of such an evaluation is used.
The full generalized Mackey decomposition is unnecessary for this particular
refutation, and inserting the standard parabolic S_2 into S_3 would be cosmetic
unless a concrete extra construction is supplied. A formalization would need
the small typed presentation/trace bridge; it is not already delivered by
an existing owner theorem about arbitrary presented Brauer categories.
Thus: high confidence in the stated-conjecture refutation; honest, limited
owner-theory fit through its group-dot and adjunction calculus, not a claim
that Mackey automatically proves affine-basis independence.

## 2. Composite-r dual towers of groups: do not endorse a full solution

Gaetz arXiv:1803.11168v2 (22 February2019) is still the latest version listed
by arXiv. Definition1.3 imposes ResInd−IndRes=rI on the COMPLEX
representation-ring vector space of a nested finite-group tower. Conjecture1.6
asks (a) differential towers to be wreath towers of a fixed abelian A of
order r, and (b) arbitrary dual towers to be wreath towers of a fixed group H
of order r, including the weighted Young-product graph classification.
Theorem1.5 proves r=1 or prime. The original proof was read through the
normal-closure argument, Lemmas2.6–2.8 and the reflection-group conclusion.
A bounded exact-term search found no general later resolution, but this does
not certify worldwide openness.

Mackey directly expands ResInd, and the dual relation forces order r^n n!.
Those facts do not construct compatible G_a×G_b embeddings or a strong tower
structure. Section1.3 explicitly distinguishes this missing structure from
strong towers of algebras, where a PSH Hopf-algebra classification would apply.
Promoting the representation-ring commutator to all required coherent group
and bimodule maps is an unsolved bridge in that proposed route.

Prime-specific proof steps also remain substantial: the base-case group
classification uses order2r², and Lemma2.8 uses faithful nontrivial linear
characters of C_r to obtain a faithful irreducible reflection representation.
Noncyclic abelian groups have no faithful linear character, and nonabelian H
has higher branching multiplicities, so the multiplicity-free graph lemmas
cannot just be recycled. No complete substitute argument was found.

Verdict: promising thematic match for generalized Mackey, but NOT a complete
credible full-proof route at present. Do not call it high-confidence solvable
merely from the diagram machinery.

## Actions and provenance

Read-only research only: no publishing, repository changes, workflow dispatch,
external messages or additional agents. All downloaded source copies, PDF
page renderings and exact finite checks are under this temporary directory.
The excluded already-worked targets were not proposed again.
