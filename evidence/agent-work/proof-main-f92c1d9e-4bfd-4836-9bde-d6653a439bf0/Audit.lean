import Native

open AffineFrobeniusBrauerPresentation

example {K A : Type*} [Field K] {H : Nat × Nat → Type*} (b : Nat × Nat)
    (op : DiagramOperations K A H)
    (assoc : ∀ x y z : H b, op.add (op.add x y) z = op.add x (op.add y z))
    (comm : ∀ x y : H b, op.add x y = op.add y x)
    (rightZero : ∀ x : H b, op.add x (op.zero b) = x)
    (rightNeg : ∀ x : H b, op.add x (op.scale (-1) x) = op.zero b)
    (scaleAdd : ∀ k (x y : H b), op.scale k (op.add x y) = op.add (op.scale k x) (op.scale k y))
    (addScale : ∀ k l (x : H b), op.scale (k + l) x = op.add (op.scale k x) (op.scale l x))
    (mulScale : ∀ k l (x : H b), op.scale (k * l) x = op.scale k (op.scale l x))
    (oneScale : ∀ x : H b, op.scale 1 x = x) (k : K) (x y : H b) :
    letI := op.addCommGroup b assoc comm rightZero rightNeg
    letI := op.module b assoc comm rightZero rightNeg scaleAdd addScale mulScale oneScale
    (0 : H b) = op.zero b ∧ x + y = op.add x y ∧ k • x = op.scale k x := by
  exact ⟨rfl, rfl, rfl⟩

#print axioms AffineFrobeniusBrauerPresentation.RuleProjection.mem_rule
#print axioms AffineFrobeniusBrauerPresentation.RuleProjection.tensor_zero
#print axioms AffineFrobeniusBrauerPresentation.RuleProjection.superinterchange
#print axioms AffineFrobeniusBrauerPresentation.RuleProjection.dot_cross
