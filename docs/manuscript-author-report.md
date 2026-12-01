# Manuscript author report

Completed English manuscript and PDF:

* `english/affine-frobenius-brauer-counterexample.tex`
* `english/affine-frobenius-brauer-counterexample.pdf` (5 pages)

The final source SHA256 is
`4ec3c94a125bc62d1dcf3381b055a3d8adeb106cb950917d711199aa3ba0bd5a`.
The final PDF SHA256 is
`84ae6ffca8e1a3a4fd4d8ac83e057efdb99e1b38d4596032401a050e47cfdc67`.
Full successful build logs, commands/package requirements, extracted PDF text,
link URIs, page-bound checks and hashes are in `evidence/english-build/`.

## Scope and proof structure

The abstract paraphrases the full printed universal Conjecture4.4 of the
published arXiv2403.09103v2: all permitted algebras, the specified arbitrary
homogeneous involution-eigenbases, all r,s and the actual set of decorated
matching morphisms with admissible bubbles. The article refutes that claim;
it does not replace it by an amended cocenter-based basis theorem.

The only main proved declarations are:

1. **Lemma2.1, Cyclic token closure.** Over the purely even case, derives
   beta_n(ab)=beta_n(ba) internally from the exact token composition,
   cap/cup duality and dot-token commutation relations, for every n≥0.
   The numbered calculation leaves affine dots on their original leg and
   identifies the commutator-span kernel by linearity.
2. **Proposition3.1, All algebra and basis hypotheses.** Verifies A=C[S3],
   the identity-coefficient Frobenius trace, complex-LINEAR inversion,
   explicit full positive/negative eigenbases, nonzero self-dual a=(12)−(23),
   and x=(12)(132), y=(123) with xy−yx=a. Its five numbered steps are
   intended for direct Lean replication.
3. **Theorem4.1, Refutation of the printed universal conjecture.** Shows
   beta_0(a)=0, verifies every relevant Definition4.3 condition for the
   identity through-string plus this bubble at r=s=1, and proves the actual
   set of morphisms contains zero. The singleton coefficient witness makes
   deduplication irrelevant. The boundary is positive, and no numerical
   evaluation or assumed faithfulness supplies the zero relation.

The owner's actual role is stated in the abstract and Section5: finite linear
eligible group-dot labels, multiplication/inversion, and cup/cap adjunction
language organize the calculation. A genuine oriented regular-induction
picture is explicitly distinguished from the target's unoriented generating
token picture. The generalized parabolic Mackey theorem is not used, and
neither a comparison functor nor faithfulness is invented.

At root's request, the draft's extra v1 refutation/citation and unused
semisimplicity remark were removed. The authoritative target is v2
Conjecture4.4 only. No further result was added through a variant.

## Sources and presentation checks

The author re-read the exact latest source PDF, including pp.4–5,8–9,11,
and19–21. The cited dot-token relation is (3.12), cap duality is (3.2),
and cup duality is Lemma3.2/(3.4). Definition4.3 admits zero affine dots.
The arbitrary eigenbases are those of A itself; no cocenter hypothesis was
silently inserted.

The five-page PDF was built with latexmk/pdfLaTeX. All pages were rendered
and visually inspected. No clipping or out-of-page text block was found;
no warning or box error remains in the final log. The target and owner
pictures are visibly distinct, and their headings have separate space.
The clickable references include the original v2, its DOI, Ian Xiao's PDF
and Lean/source repository, and the consulted later Gröbner-system source.
The text retains bounded literature-reading limits and grants no worldwide
novelty guarantee.

## Boundaries of this contribution

Only English files, this report and the root-authorized English-build evidence
were written. Root owns workflow/state, source evidence, independent review
records, committing/pushing, publication and submission. No branches,
commits, pushes, workflow dispatch, Lean proofs or external messages were
created by this author. The article currently claims an English proof only;
Lean certification is explicitly separate and must be backed by later native
evidence rather than inferred from this manuscript.
