# Read-only candidate audit — 2026-12-02

## Outcome

The strongest fully resolved target found in this scout is a counterexample to **arXiv:2403.09103v2, Conjecture 4.4**, supplied for independent checking by the parent and confirmed below. It uses a purely even finite group algebra and internal cup/cap relations. Its validity does not depend on faithfulness of a representation functor. Current arXiv metadata still identifies v2 (18 September 2025) as latest and describes the work as containing a basis conjecture. I found no correction in the targeted searches, but this is **not a guarantee of novelty or worldwide open status**.

None of the four initial MathOverflow candidates is certified here as a genuinely new, fully solved research problem. In particular, the finite-index proof for MO162643 must not be advertised as resolving its unrestricted wording.

## Confirmed counterexample to arXiv:2403.09103v2, Conjecture 4.4

Read the actual supplied 23-page PDF `/tmp/lts-next-problem-20261202/2403.09103v2.pdf`; text extraction and relevant page renders are in `quantum-sources/`. Exact definition locators: pp.4–5, Definitions 2.1 and 2.2; p.8, Definition 3.1 and relations (3.1)–(3.2); p.9, Lemma 3.2/(3.4); p.20, basis choices immediately before Definition 4.3 and that definition; p.21, Conjecture 4.4. The category in that conjecture is unspecialized AB(A,star). The needed relations already hold in the underlying non-affine category, so adjoining affine dots cannot invalidate the equality.

**Hypotheses.** Work over C. Let A=C[S3], entirely in parity zero. Let tr pick the identity coefficient and let star be complex-linear extension of g↦g⁻¹. Then tr(xy)=tr(yx); the matrix of the pairing on the group basis is the inverse-permutation matrix, hence nondegenerate; star is involutive and anti-multiplicative and preserves tr. Thus this is a permitted symmetric involutive Frobenius superalgebra. There is no requirement here that A be commutative, a division algebra, or central simple; finite group algebras are expressly among Examples 2.3.

**Internal cyclicity.** Write τ_a:I→I for the token, ε:I⊗I→1 for the cap, η:1→I⊗I for the cup, and

    β₀(a) = ε (τ_a ⊗ 1) η.

The token relations make a↦τ_a linear and multiplicative. The cap-slide and cup-slide relations give

    ε(τ_a⊗1) = ε(1⊗τ_(a*))
    (1⊗τ_(a*))η = (τ_a⊗1)η.

Consequently, using interchange on distinct tensor factors,

    β₀(ab)
      = ε(τ_a⊗1)(τ_b⊗1)η
      = ε(1⊗τ_(a*))(τ_b⊗1)η
      = ε(τ_b⊗1)(1⊗τ_(a*))η
      = ε(τ_b⊗1)(τ_a⊗1)η
      = β₀(ba).

All morphisms in this calculation are even, so there is no super sign. This proves an equality in the presented category, rather than just equality after applying an action. In particular β₀ vanishes on ordinary commutators and is invariant under conjugation by units.

**A permitted zero-labelled basis element.** Set t=(12), u=(23), v=(13), c=(123). Since ctc⁻¹=u, cyclicity gives β₀(t)=β₀(u). Let a=t−u. This is nonzero and star-fixed, but β₀(a)=0. The following is a valid eigenbasis:

    B₊ = {1, t−u, u, v, c+c⁻¹},
    B₋ = {c−c⁻¹}.

Indeed the three transpositions and 1 are independently fixed, while the two 3-cycles split into their sum and difference. Characteristic zero makes this an invertible basis change; all elements are parity homogeneous.

Definition 4.3 permits a zero-dot bubble labelled by every element of B₊. Zero dots are allowed: the paper explicitly discusses n=0 in Lemmas 4.1–4.2. With r=s=0, take the empty Brauer diagram and add the single bubble β₀(t−u). Thus **the zero morphism belongs to the asserted set D(0,0)**, which therefore cannot be a vector-space basis. Taking a set of morphisms rather than an indexed list does not rescue the conjecture: a set containing zero is still linearly dependent.

The tailored basis is useful: merely showing β₀(t)=β₀(u) for a different basis would need care because the paper calls D a set of morphisms, potentially collapsing duplicates. The zero-element argument avoids that ambiguity.

**Structural explanation and limits.** Closure factors through the cocenter A/[A,A], and also identifies a with a*. The conjecture indexes bubbles using bases of the full star eigenspaces of A. For C[S3], the full fixed space has dimension 5, whereas the cocenter has dimension 3 and star acts trivially on it. This explains the obstruction; it does not by itself prove a repaired affine basis theorem. Nor does the counterexample refute the already proved special case A=C.

**Owner-theory connection.** Ian Xiao's group-algebra diagram theory supports the relevant perspective: eligible linear labels, multiplication, cup/cap slides and straightening, and evaluation of closed traces. Its main Mackey/parabolic decomposition is not needed for this small obstruction. It does not automatically identify the owner's bimodule diagram category with this paper's affine Frobenius Brauer category. The proof above checks the latter's actual generators and relations directly; that is the mathematically sufficient connection. No formal Lean claim is made.

## Initial MathOverflow candidates

Official StackExchange API was read for all four questions, all their answers, and all their public question comments, using site=mathoverflow, filter=withbody, pagesize=100. Raw JSON is retained in `quantum-sources/{questions,answers,comments}.json`. The answers endpoint returned zero items and has_more=false; all four questions have answer_count=0. There are three public comments in total. This establishes their current posting status, not mathematical openness.

### MO162643: finite-index theorem, unrestricted gap

Original question: https://mathoverflow.net/questions/162643/double-coset-relation-for-unique-intermediate-subgroup-with-homogeneity . It assumes a unique H<K<G and equivalent reduced permutation-group inclusions (H⊂K)∼(K⊂G), and asks HgK=KgH. Its body says “group”, without an explicit finite assumption. The finite-groups tag and finite experiments do not settle that scope.

Here is a complete **finite-group** proof. Put N=core_G(K), M=core_K(H). Homogeneity gives K/M≅G/N, hence |N|=[G:K]|M|>|M|. If N≤H then N, being K-normal, lies in M, a contradiction. Since N is G-normal, HN is a subgroup with H<HN≤K. Uniqueness of the intermediate subgroup implies HN=K. Therefore for every g,

    HgK = HgNH = HNgH = KgH.

This only uses the quotient-group isomorphism, weaker than full inclusion homogeneity. It extends to **[G:H] finite** by passing to the finite faithful permutation quotient G/core_G(H); the interval and the effective inclusions are preserved, and the set equality lifts back. For arbitrary infinite index, the order contradiction fails. No proof that N is not contained in H, and no counterexample, was established here. Do not claim the original unrestricted question solved.

The catalogue's Lean target for mo-162643 only says G is not simple under finite hypotheses. That is the question's preliminary remark, not its double-coset problem, so closing that catalogue declaration would not solve the requested mathematical question.

The one original comment links the more general MO160577 (homogeneous single-chain subfactors). Its current public API also has zero answers/comments; its group wording is likewise unrestricted. The original question's Holt link leads to MSE720542, whose answer gives a counterexample **without homogeneity** (PSL(2,11), H=C6, K=D12). That is not a counterexample to the homogeneous conjecture.

### MO352373: complete standard formula, no research novelty established

Source: https://mathoverflow.net/questions/352373/sum-of-products-of-irreducible-characters-of-the-symmetric-group-over-a-subgroup . It asks for a way to evaluate the subgroup character-product sum for arbitrary σ,τ∈S_m. In an orthogonal Young branching basis,

    Res_(S_n) V_μ = ⊕_(λ⊢n) V_λ ⊗ M_(μ,λ),

where M has basis the standard skew tableaux of μ/λ. Let A_(μ,λ)(σ) be the partial trace over M_(μ,λ) of the λ-diagonal block of ρ_μ(σ). Then

    I_(μ,ν)^(m,n)(σ,τ)
      = n! Σ_(λ⊢n) (1/f^λ) Tr(A_(μ,λ)(σ) A_(ν,λ)(τ)^T).

Proof: the character of hσ is Σλ Tr(ρ_λ(h)A_(μ,λ)(σ)); multiply and sum over h∈S_n, then use real orthogonal matrix-coefficient orthogonality, Σ_h ρλ(h)_(ij) ρκ(h)_(kl)=δλκ(n!/fλ)δikδjl. Standard adjacent-transposition Young matrices compute each A explicitly. This answers the requested general-case algorithm without a new LR rule for matrix entries. It is standard branching/Schur orthogonality, so no genuine research novelty is certified.

The comments already point out the vanishing when the restrictions have no common constituent, referencing a 2005 Rostock preprint. The converse can concern the whole function, not each evaluation: for n=1, m=3, the standard character vanishes on a transposition, although both restrictions contain the trivial S1 character. Thus do not repeat the commenter's apparent pointwise converse.

### MO423042: universal construction underspecified; arbitrary towers need more structure

Source: https://mathoverflow.net/questions/423042 . It asks to recover a two-strand degenerate affine Hecke algebra from all two-step centralizers and for a PBW analogue for every multiplicity-free tower. Bare abstract centralizers do not specify compatible JM or crossing generators. Under the natural interpretation that the proposed algebra is generated by two commuting JM variables and its coefficient subalgebra F2, arbitrary towers cannot work: take F0=F1=F2=C, F3=C², F4=M2(C), with scalar embeddings followed by the diagonal C² embedding. Every adjacent branching is multiplicity free. At n=4 the two-step centralizer is M2(C), whereas an algebra generated by F2=C and commuting Y1,Y2 has commutative images; the center of F2 adds nothing. The question only explicitly asks for a vector-space tensor factorization, so that natural generated-algebra interpretation must not be silently promoted to a literal counterexample to every conceivable reading. No precise new fully solved target is certified.

### MO469530: affine dots require additional structure

Source: https://mathoverflow.net/questions/469530 . It asks for polynomial elimination and manageable relations in sandwiches of Young idempotents in the degenerate affine Hecke algebra. Token/dot sliding in the owner's **group-algebra** theory is not a theorem about affine polynomial generators. PBW and divided-difference straightening provide an algorithm to expand an expression into polynomial×group terms, but do not by themselves show that every e_T P e_S Q e_R equals e_T F e_R with F purely polynomial for general primitive Young idempotents. No proof of that surjectivity or a concrete counterexample was completed here; no solution claim.

## Source status and provenance

Primary arXiv metadata: https://arxiv.org/abs/2403.09103 ; fixed source https://arxiv.org/html/2403.09103v2 ; journal DOI https://doi.org/10.1080/00927872.2025.2522901 . Current metadata lists v2 as the published version, with expanded/corrected Section 4. The acknowledgments mention an earlier conjecture issue; this does not constitute a published correction of the present cocenter obstruction.

Targeted web searches for the exact title with erratum, Conjecture 4.4, cocenter, and 2026 basis theorem found no correction of this claim. A related newer paper, arXiv:2609.25159 (Monoidal Gröbner systems and categories of affine Brauer type), was downloaded and text searched; its 96 pages contain no Frobenius/Samchuck/cocenter/2403.09103 reference. That is limited negative evidence, not a completeness claim.

No repository edits, proof workflow transitions, publication, or external messages were made. Reports and fetched evidence remain under /tmp.
