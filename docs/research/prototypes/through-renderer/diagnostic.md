# Through renderer: source-only staging diagnostic

Read at 2026-12-02 00:23 UTC. Snapshots and exact hashes are in `source-bindings.json`. Live worker files were read only; no compiler, native edit, review or proof credit. The main snapshot is `snapshot-RenderFocused.lean`, SHA256 `ef17bb9677a47c59c86843d5ea02e414fcf79f0f2f0354edb714c22a06b0a46e`.

## What the actual evidence establishes

The latest nonempty historical logs identify ordinary already-repaired shape/API failures: the old generic composite needed its lets unfolded before rewrite; the old `premiseType` application needed the dependent quantified domain; the bubble decoration is a List coerced to a Multiset; and an earlier evaluator exposure did not find `Multiset.toList`. These are not mathematical defects or final compile results.

The captured current `proof-stage.txt` says `change D.2.1 d`, and `meta-stage.txt` says `let (_, next)`. In the current source (snapshot lines 278–305), `have rendered := cert.1 d`, singleton-list congruence construction, and assertion of `renderedSingleton` all precede the marker at line 320. The next command is the large equality `change ... at renderedSingleton` (321–322). Thus the current captured run has reached that equality-conversion boundary. Its empty `RenderFocused10.log` does not establish which internal suboperation dominates, whether later diagnostic rendering is involved, or any completed proof. Do not attribute all prior elapsed time to this one command.

## Exact source relation that must be preserved

The native D definition's `renderIn` (lines 143–212) is genuinely polymorphic in `H : Nat × Nat → Type` and in identity, cup, cap, crossing, dot, token, stacking and tensor. Geometry is interpreted only through those arguments. Its local `shift` (151–153) is definitionally the already compiled generic `AffineFrobeniusBrauerPresentation.shift` (62–64). The concrete quotient/presentation is introduced only after that generic evaluator, at D line 213. Certificate field `cert.1 d` is the actual relation

```text
D.2.1 d = renderIn actualIdentity actualCup actualCap actualCross
  actualDot actualToken actualStack actualTensor D.1 d.
```

The source is not an arbitrary representation. For the supplied through-string diagram, the cut halves are empty, the live list is `[0]`, the mark is `(inl iOne,0)`, and its bubble multiset orders to the singleton `(inl iA,0)`. The existing `native_word_empty`, `bottom_eq`, `top_eq`, partner equalities and singleton equation provide exactly that geometric input. No all-matching normalizer, new algebra hypothesis or theorem about faithfulness is needed.

## Smallest principled repair to try

Move **the evaluator computation**, not the whole membership theorem, before concrete specialization. Introduce one local generic equality whose left side is the *identical source `renderIn` body* applied to abstract `H` and `DiagramOperations K A H`, the empty-half through diagram and singleton bubble. Its right side is precisely the five-stack expression already written at snapshot 321–322:

```text
S (S (S (S (L (I 0) (mark iOne)) (I 1))
  (T (I 1) (U closure (I 0)))) (I 1)) (L (I 0) (I 1)).
```

Prove it while the operations and H are free variables: unfold only the local renderer/row/zero-dot/empty-word definitions, use the supplied partner and list equations, and eliminate the boundary transports. `shift h k f = f` for `h : a=a`, `k : b=b` is just proof irrelevance/reflexive transport over abstract H; it must not force any quotient implementation. First substitute the singleton list by `congrArg` into the *generic bubble-row function*. Leave tokens and composition uninterpreted. No category relations are needed for this computation.

Only after that equality is checked, instantiate its eight operation arguments at the actual P-derived operations. Then use an explicitly typed transitivity term

```text
(cert.1 d).trans (genericSourceRendererEquality actualH actualOps ...)
```

instead of `change` on the already specialized large Eq. Reuse the existing checked generic `reduce_vertical_composite` for the subsequent unit/interchange simplification and the actual RightTokenClosure certificate for the actual quotient equality. The exact native renderer-to-generic-body connection must itself be checked (definitionally identical source body/operations); a lemma merely for an analogous independently defined renderer would not discharge it.

A still smaller possible staging change is to destruct a generalized result of `constructD givenRepresentative` into free representative/render/set/certificate variables before introducing `d`; that keeps the left renderer/proof projections frozen. It does not abstract the concrete evaluator on the right, so it is only an optional isolation experiment, not a proven fix. Unrestricted reducibility changes, making an unproved renderer equation an interface assumption, or replacing the actual D set by a generic model are not recommended.

The concrete outstanding formal statement is the generic source-renderer computation plus its exact native specialization. I have not compiled that helper, so neither its source-level performance advantage nor completion is claimed. This diagnostic preserves the English endpoint and all actual-D membership certificates.
