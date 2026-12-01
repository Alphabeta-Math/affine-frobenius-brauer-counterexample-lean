# Independent evaluation: arXiv:2403.09103v2, Conjecture 4.4

Conclusion: the conjecture as printed is false. A permitted eigenspace basis can contain a nonzero commutator whose admissible bubble is internally zero. Both M_2(C) with transpose and C[S_3] with linear inversion supply complete examples. The latter overlaps concretely with the owner's finite complex linear group-element dot labels, but the proof of zero below is a direct consequence of the paper's own relations; no Mackey/parabolic theorem or faithful comparison functor is needed or asserted.

## Exact source and reading

Source: Saima Samchuck-Schnarch, *Affine Frobenius Brauer Categories*, arXiv:2403.09103v2 (18 September 2025), https://arxiv.org/pdf/2403.09103v2 . The arXiv abstract page downloaded in this directory lists v2 as latest and describes it as the published version with an expanded and corrected Section 4. I read the exact v2 PDF relevant passages, visually inspected PDF pp. 8–9 and 20 (including graphical relations), and extracted the other relevant pages with PyMuPDF. Relevant PDF-page/printed-page numbers agree.

- p. 3, §2.1: base field of characteristic different from 2.
- pp. 4–5, Definitions 2.1–2.2: finite-dimensional associative unital algebra, even nondegenerate symmetric trace, compatible even linear anti-involution. Involution is linear, not conjugate-linear.
- p. 8, Definition 3.1, (3.2): token linearity, multiplication, and token slide across a cap with involution.
- p. 9, Lemma 3.2, (3.4): corresponding token slide across a cup.
- p. 11, Definition 3.7, (3.12): affine dot commutes with every token; the dot is even. The unspecialized AB(A,*) is obtained by adjoining the dot to B(A,*).
- p. 8, (3.3), and p. 11 immediately after (3.12): bubble evaluations are extra relations only for separately named specialized quotients B(A,*,d), AB(A,*,d). Conjecture 4.4 uses unspecialized AB(A,*).
- pp. 18–19, beginning §4 and Lemmas 4.1–4.2: n=0 is explicitly included and discussed. Thus the n in admissible bubbles may be zero. Our n=2 example also avoids reliance on this.
- p. 20, paragraph preceding Definition 4.3: B_1 and B_{-1} are homogeneous bases of the actual involution eigenspaces E_1,E_{-1} in A, with no cocenter quotient or extra restriction.
- p. 20, Definition 4.3: a bubble with n even and token a in B_1 is admissible; one-element bubble chains are permitted. D^{bullet circle}(r,s) is explicitly a set of morphisms obtained from Brauer matchings by basis-token decoration and adjoining such a chain.
- p. 21, Conjecture 4.4: this set is asserted to be a k-basis for every r,s in N.

I did not independently audit the lengthy proof of Theorem 3.11 or the cited non-affine basis theorem. Neither is an input to the counterexample.

## Internal cyclic identity (purely even A)

Write X for the generating object, eta:1 -> X tensor X for the cup, epsilon:X tensor X -> 1 for the cap, T_a:X -> X for the token a, and x for the affine dot. Put

    beta_n(a) = epsilon (id tensor (x^n T_a)) eta.

This is exactly the admissible bubble drawn on p. 20: its token is on the right branch, with dots above it. The identities needed are

    T_a T_b = T_ab,
    (id tensor T_b) eta = (T_{b*} tensor id) eta,
    epsilon (T_{b*} tensor id) = epsilon (id tensor T_b),
    T_b x = x T_b.

They are respectively (3.2), (3.4), (3.2) with label b*, and (3.12). All morphisms used here are even, so interchange introduces no sign. Hence, for every a,b in A and n >= 0,

    beta_n(ab)
      = epsilon (id tensor x^n T_a T_b) eta
      = epsilon (id tensor x^n T_a)(T_{b*} tensor id) eta
      = epsilon (T_{b*} tensor id)(id tensor x^n T_a) eta
      = epsilon (id tensor T_b x^n T_a) eta
      = epsilon (id tensor x^n T_b T_a) eta
      = beta_n(ba).

By token linearity, beta_n([a,b])=0. At n=0 the dot relation is unnecessary. This is an identity in the presented category itself, not an inference from a representation annihilating a diagram.

## Complete group-algebra counterexample

Let k=C and A=C[S_3], entirely even. Define tr(sum c_g g)=c_e and (sum c_g g)*=sum c_g g^{-1}, preserving coefficients.

1. A is unital associative and six-dimensional. The trace pairing is nondegenerate because the group basis has dual basis g^{-1}: tr(g h)=1 exactly when h=g^{-1}. It is symmetric by the same formula, extended bilinearly.
2. Linear inversion is a self-inverse C-linear anti-automorphism and preserves the identity coefficient. The trace and involution are even. Thus all Definitions 2.1–2.2 hypotheses hold. The paper also explicitly mentions finite group algebras as examples in Examples 2.3, p. 5.
3. Put t=(12), u=(23), v=(13), c=(123), c^{-1}=(132). The inversion eigenspaces have bases

       B_1 = {e, t-u, u, v, c+c^{-1}},
       B_{-1} = {c-c^{-1}}.

   Every listed vector has the asserted eigenvalue. These are bases because {e,t,u,v,c,c^{-1}} is the group basis, and replacing t by t-u and c,c^{-1} by their sum/difference is invertible over C. All vectors are even, hence the bases are homogeneous. If needed, choose the earlier teleporter basis B_A to be their union.
4. Conjugation by c takes t to u. In the associative group algebra,

       a := t-u = t-c t c^{-1} = [t c^{-1}, c].

   Therefore beta_n(a)=0 for every n >= 0 by the internal cyclic identity. In particular beta_0(a) and beta_2(a) are both admissible bubbles because a is in B_1 and 0,2 are even.
5. Take r=s=1. The single straight (1,1)-Brauer matching decorated with the token e (and no dots), together with the one-element admissible bubble chain beta_2(a) on its right, satisfies every placement condition in Definition 4.3. It is a member of D^{bullet circle}(1,1), and its represented morphism is id_X tensor beta_2(a)=0. A set containing zero cannot be linearly independent. This disproves Conjecture 4.4 without relying on whether r=s=0 is admitted.

The fact the paper defines a set of morphisms rather than an indexed family does not rescue this example: the zero morphism itself is a member. Merely pointing to two duplicate conjugate-labeled bubbles would be weaker, since duplicate elements might disappear on passing to a set; using the difference basis explicitly avoids that issue.

## Independent matrix counterexample

Take A=M_2(C), entirely even, tr=ordinary matrix trace, *=transpose. The matrix units have duals E_ji, establishing nondegeneracy; tr(ab)=tr(ba), transpose is a linear involutive anti-automorphism, and trace is transpose invariant. Set

    I=E11+E22, H=E11-E22, S=E12+E21, K=E12-E21.
    B_1={I,H,S}, B_{-1}={K}.

These are homogeneous bases of symmetric and skew-symmetric matrices. H=[E12,E21] is nonzero, hence beta_0(H)=beta_2(H)=0 internally. The same (1,1) diagram with I-token and this admissible bubble is zero. The originally proposed S also works, since S=[E11,E12-E21].

## Relation to the owner's diagrams and limits

I inspected the owner's README.md, DIAGRAMS.md, MackeyDiagrams/Dot.lean, and the declarations/documentation around Proofs/CupCapDotSlides.lean. Their dots are finite complex linear combinations of eligible group elements, with supported labels individually satisfying an intertwining condition; inversion of downward labels preserves coefficients. For the trivial source subgroup H={1} in G=S_3 and its unique embedding, every group element is eligible. Thus t-u is literally an allowed finite linear dot label in this part of the owner's existing language. Cup/cap dot slides are also explicitly present (README pp. corresponding lines 136–140; CupCapDotSlides theorem and support declarations).

This is a concrete algebra/label overlap, and the source of the cyclicity observation is closely aligned with the owner's cup/cap dot calculus. It is not evidence that the owner's subgroup/parabolic Mackey decomposition proves the general affine Brauer statement or that the two diagram categories have been faithfully identified. No such comparison theorem was checked or used. The rigorous counterexample above comes from the four displayed relations in the target category itself and standard group-algebra arithmetic.

A necessary repair is to account for commutator/cocenter relations in bubble labels; quotienting only by involution eigenspaces omits them. The argument does not establish a corrected full basis theorem. In the group algebra example these relations express conjugacy invariance of closed token bubbles. No worldwide novelty or absence of a later correction is claimed beyond verifying the latest arXiv version's printed statement.
