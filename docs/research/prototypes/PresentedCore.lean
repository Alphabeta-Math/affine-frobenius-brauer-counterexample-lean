/-
Optional scratch prototype. NOT a native endpoint or full AB presentation.
Structural syntax/quotient code adapted from Mathlib
CategoryTheory/Monoidal/Free/Basic.lean at
65d730f7150f21fdfa32f3e73a3f549c1f96a0e9.
Original copyright (c) 2021 Markus Himmel, Apache 2.0.
The added relations are cap-token sliding and the two snakes only.
Tokens are formal involutive pairs (a,p), with star (a,p)=(a,!p).
Crossing and affine-dot generators are present but no affine relation is imposed.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

universe v' u u'

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u}

section

variable (C)

-- Don't generate unnecessary `sizeOf_spec` or `injEq` lemmas
-- which the `simpNF` linter will complain about.
set_option genSizeOfSpec false in
set_option genInjectivity false in
/--
Object syntax has one strand object and the formal tensor/unit operations.
The parameter C supplies token labels.
-/
inductive RawMonoidal (C : Type u) : Type u
  | of : RawMonoidal C
  | unit : RawMonoidal C
  | tensor : RawMonoidal C → RawMonoidal C → RawMonoidal C
  deriving Inhabited

end

local notation "F" => RawMonoidal

namespace RawMonoidal

/-- Formal compositions and tensor products of identities, unitors and associators. The morphisms
of the free monoidal category are obtained as a quotient of these formal morphisms by the
relations defining a monoidal category. -/
inductive Hom : F C → F C → Type u
  | id (X) : Hom X X
  | α_hom (X Y Z : F C) : Hom ((X.tensor Y).tensor Z) (X.tensor (Y.tensor Z))
  | α_inv (X Y Z : F C) : Hom (X.tensor (Y.tensor Z)) ((X.tensor Y).tensor Z)
  | l_hom (X) : Hom (unit.tensor X) X
  | l_inv (X) : Hom X (unit.tensor X)
  | ρ_hom (X : F C) : Hom (X.tensor unit) X
  | ρ_inv (X : F C) : Hom X (X.tensor unit)
  | cup : Hom unit (of.tensor of)
  | cap : Hom (of.tensor of) unit
  | token (a : C) (p : Bool) : Hom of of
  | cross : Hom (of.tensor of) (of.tensor of)
  | dot : Hom of of
  | comp {X Y Z} (f : Hom X Y) (g : Hom Y Z) : Hom X Z
  | whiskerLeft (X : F C) {Y₁ Y₂} (f : Hom Y₁ Y₂) : Hom (X.tensor Y₁) (X.tensor Y₂)
  | whiskerRight {X₁ X₂} (f : Hom X₁ X₂) (Y : F C) : Hom (X₁.tensor Y) (X₂.tensor Y)
  | tensor {W X Y Z} (f : Hom W Y) (g : Hom X Z) : Hom (W.tensor X) (Y.tensor Z)

local infixr:10 " ⟶ᵐ " => Hom

/-- The morphisms of the free monoidal category satisfy 21 relations ensuring that the resulting
category is in fact a category and that it is monoidal. -/
inductive HomEquiv : ∀ {X Y : F C}, (X ⟶ᵐ Y) → (X ⟶ᵐ Y) → Prop
  | snakeLeft : HomEquiv
      ((Hom.cup.whiskerRight of).comp ((Hom.α_hom of of of).comp
         (Hom.cap.whiskerLeft of)))
      ((Hom.l_hom of).comp (Hom.ρ_inv of))
  | snakeRight : HomEquiv
      ((Hom.cup.whiskerLeft of).comp ((Hom.α_inv of of of).comp
         (Hom.cap.whiskerRight of)))
      ((Hom.ρ_hom of).comp (Hom.l_inv of))
  | capToken (a : C) (p : Bool) : HomEquiv
      ((Hom.token a p).whiskerRight of |>.comp Hom.cap)
      ((Hom.token a (!p)).whiskerLeft of |>.comp Hom.cap)
  | refl {X Y} (f : X ⟶ᵐ Y) : HomEquiv f f
  | symm {X Y} (f g : X ⟶ᵐ Y) : HomEquiv f g → HomEquiv g f
  | trans {X Y} {f g h : X ⟶ᵐ Y} : HomEquiv f g → HomEquiv g h → HomEquiv f h
  | comp {X Y Z} {f f' : X ⟶ᵐ Y} {g g' : Y ⟶ᵐ Z} :
      HomEquiv f f' → HomEquiv g g' → HomEquiv (f.comp g) (f'.comp g')
  | whiskerLeft (X) {Y Z} (f f' : Y ⟶ᵐ Z) :
      HomEquiv f f' → HomEquiv (f.whiskerLeft X) (f'.whiskerLeft X)
  | whiskerRight {Y Z} (f f' : Y ⟶ᵐ Z) (X) :
      HomEquiv f f' → HomEquiv (f.whiskerRight X) (f'.whiskerRight X)
  | tensor {W X Y Z} {f f' : W ⟶ᵐ X} {g g' : Y ⟶ᵐ Z} :
      HomEquiv f f' → HomEquiv g g' → HomEquiv (f.tensor g) (f'.tensor g')
  | tensorHom_def {X₁ Y₁ X₂ Y₂} (f : X₁ ⟶ᵐ Y₁) (g : X₂ ⟶ᵐ Y₂) :
      HomEquiv (f.tensor g) ((f.whiskerRight X₂).comp (g.whiskerLeft Y₁))
  | comp_id {X Y} (f : X ⟶ᵐ Y) : HomEquiv (f.comp (Hom.id _)) f
  | id_comp {X Y} (f : X ⟶ᵐ Y) : HomEquiv ((Hom.id _).comp f) f
  | assoc {X Y U V : F C} (f : X ⟶ᵐ U) (g : U ⟶ᵐ V) (h : V ⟶ᵐ Y) :
      HomEquiv ((f.comp g).comp h) (f.comp (g.comp h))
  | id_tensorHom_id {X Y} : HomEquiv ((Hom.id X).tensor (Hom.id Y)) (Hom.id _)
  | tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : F C} (f₁ : X₁ ⟶ᵐ Y₁) (f₂ : X₂ ⟶ᵐ Y₂)
      (g₁ : Y₁ ⟶ᵐ Z₁) (g₂ : Y₂ ⟶ᵐ Z₂) :
    HomEquiv ((f₁.tensor f₂).comp (g₁.tensor g₂)) ((f₁.comp g₁).tensor (f₂.comp g₂))
  | whiskerLeft_id (X Y) : HomEquiv ((Hom.id Y).whiskerLeft X) (Hom.id (X.tensor Y))
  | id_whiskerRight (X Y) : HomEquiv ((Hom.id X).whiskerRight Y) (Hom.id (X.tensor Y))
  | α_hom_inv {X Y Z} : HomEquiv ((Hom.α_hom X Y Z).comp (Hom.α_inv X Y Z)) (Hom.id _)
  | α_inv_hom {X Y Z} : HomEquiv ((Hom.α_inv X Y Z).comp (Hom.α_hom X Y Z)) (Hom.id _)
  | associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} (f₁ : X₁ ⟶ᵐ Y₁) (f₂ : X₂ ⟶ᵐ Y₂) (f₃ : X₃ ⟶ᵐ Y₃) :
      HomEquiv (((f₁.tensor f₂).tensor f₃).comp (Hom.α_hom Y₁ Y₂ Y₃))
        ((Hom.α_hom X₁ X₂ X₃).comp (f₁.tensor (f₂.tensor f₃)))
  | ρ_hom_inv {X} : HomEquiv ((Hom.ρ_hom X).comp (Hom.ρ_inv X)) (Hom.id _)
  | ρ_inv_hom {X} : HomEquiv ((Hom.ρ_inv X).comp (Hom.ρ_hom X)) (Hom.id _)
  | ρ_naturality {X Y} (f : X ⟶ᵐ Y) :
      HomEquiv ((f.whiskerRight unit).comp (Hom.ρ_hom Y)) ((Hom.ρ_hom X).comp f)
  | l_hom_inv {X} : HomEquiv ((Hom.l_hom X).comp (Hom.l_inv X)) (Hom.id _)
  | l_inv_hom {X} : HomEquiv ((Hom.l_inv X).comp (Hom.l_hom X)) (Hom.id _)
  | l_naturality {X Y} (f : X ⟶ᵐ Y) :
      HomEquiv ((f.whiskerLeft unit).comp (Hom.l_hom Y)) ((Hom.l_hom X).comp f)
  | pentagon {W X Y Z} :
      HomEquiv
        (((Hom.α_hom W X Y).whiskerRight Z).comp
          ((Hom.α_hom W (X.tensor Y) Z).comp ((Hom.α_hom X Y Z).whiskerLeft W)))
        ((Hom.α_hom (W.tensor X) Y Z).comp (Hom.α_hom W X (Y.tensor Z)))
  | triangle {X Y} :
      HomEquiv ((Hom.α_hom X unit Y).comp ((Hom.l_hom Y).whiskerLeft X))
        ((Hom.ρ_hom X).whiskerRight Y)

/-- We say that two formal morphisms in the free monoidal category are equivalent if they become
equal if we apply the relations that are true in a monoidal category. No thinness claim is made after adding token and duality generators. -/
instance setoidHom (X Y : F C) : Setoid (X ⟶ᵐ Y) :=
  ⟨HomEquiv, ⟨HomEquiv.refl, HomEquiv.symm _ _, HomEquiv.trans⟩⟩

section

open RawMonoidal.HomEquiv

instance categoryRawMonoidal : Category.{u} (F C) where
  Hom X Y := Quotient (RawMonoidal.setoidHom X Y)
  id X := ⟦Hom.id X⟧
  comp := Quotient.map₂ Hom.comp (fun _ _ hf _ _ hg ↦ HomEquiv.comp hf hg)
  id_comp := by
    rintro X Y ⟨f⟩
    exact Quotient.sound (id_comp f)
  comp_id := by
    rintro X Y ⟨f⟩
    exact Quotient.sound (comp_id f)
  assoc := by
    rintro W X Y Z ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact Quotient.sound (assoc f g h)

instance : MonoidalCategory (F C) where
  tensorObj X Y := RawMonoidal.tensor X Y
  tensorHom := Quotient.map₂ Hom.tensor (fun _ _ hf _ _ hg ↦ HomEquiv.tensor hf hg)
  whiskerLeft X _ _ f := Quot.map (fun f ↦ Hom.whiskerLeft X f) (fun f f' ↦ .whiskerLeft X f f') f
  whiskerRight f Y := Quot.map (fun f ↦ Hom.whiskerRight f Y) (fun f f' ↦ .whiskerRight f f' Y) f
  tensorHom_def {W X Y Z} := by
    rintro ⟨f⟩ ⟨g⟩
    exact Quotient.sound (tensorHom_def _ _)
  id_tensorHom_id _ _ := Quot.sound id_tensorHom_id
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} := by
    rintro ⟨f₁⟩ ⟨f₂⟩ ⟨g₁⟩ ⟨g₂⟩
    exact Quotient.sound (tensorHom_comp_tensorHom _ _ _ _)
  whiskerLeft_id X Y := Quot.sound (HomEquiv.whiskerLeft_id X Y)
  id_whiskerRight X Y := Quot.sound (HomEquiv.id_whiskerRight X Y)
  tensorUnit := RawMonoidal.unit
  associator X Y Z :=
    ⟨⟦Hom.α_hom X Y Z⟧, ⟦Hom.α_inv X Y Z⟧, Quotient.sound α_hom_inv, Quotient.sound α_inv_hom⟩
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} := by
    rintro ⟨f₁⟩ ⟨f₂⟩ ⟨f₃⟩
    exact Quotient.sound (associator_naturality _ _ _)
  leftUnitor X := ⟨⟦Hom.l_hom X⟧, ⟦Hom.l_inv X⟧, Quotient.sound l_hom_inv, Quotient.sound l_inv_hom⟩
  leftUnitor_naturality {X Y} := by
    rintro ⟨f⟩
    exact Quotient.sound (l_naturality _)
  rightUnitor X :=
    ⟨⟦Hom.ρ_hom X⟧, ⟦Hom.ρ_inv X⟧, Quotient.sound ρ_hom_inv, Quotient.sound ρ_inv_hom⟩
  rightUnitor_naturality {X Y} := by
    rintro ⟨f⟩
    exact Quotient.sound (ρ_naturality _)
  pentagon _ _ _ _ := Quotient.sound pentagon
  triangle _ _ := Quotient.sound triangle

@[simp]
theorem mk_comp {X Y Z : F C} (f : X ⟶ᵐ Y) (g : Y ⟶ᵐ Z) :
    ⟦f.comp g⟧ = @CategoryStruct.comp (F C) _ _ _ _ ⟦f⟧ ⟦g⟧ :=
  rfl

@[simp]
theorem mk_tensor {X₁ Y₁ X₂ Y₂ : F C} (f : X₁ ⟶ᵐ Y₁) (g : X₂ ⟶ᵐ Y₂) :
    ⟦f.tensor g⟧ = @MonoidalCategory.tensorHom (F C) _ _ _ _ _ _ ⟦f⟧ ⟦g⟧ :=
  rfl

@[simp]
theorem mk_whiskerLeft (X : F C) {Y₁ Y₂ : F C} (f : Y₁ ⟶ᵐ Y₂) :
    ⟦f.whiskerLeft X⟧ = MonoidalCategory.whiskerLeft (C := F C) (X := X) (f := ⟦f⟧) :=
  rfl

@[simp]
theorem mk_whiskerRight {X₁ X₂ : F C} (f : X₁ ⟶ᵐ X₂) (Y : F C) :
    ⟦f.whiskerRight Y⟧ = MonoidalCategory.whiskerRight (C := F C) (f := ⟦f⟧) (Y := Y) :=
  rfl

@[simp]
theorem mk_id {X : F C} : ⟦Hom.id X⟧ = 𝟙 X :=
  rfl

@[simp]
theorem mk_α_hom {X Y Z : F C} : ⟦Hom.α_hom X Y Z⟧ = (α_ X Y Z).hom :=
  rfl

@[simp]
theorem mk_α_inv {X Y Z : F C} : ⟦Hom.α_inv X Y Z⟧ = (α_ X Y Z).inv :=
  rfl

@[simp]
theorem mk_ρ_hom {X : F C} : ⟦Hom.ρ_hom X⟧ = (ρ_ X).hom :=
  rfl

@[simp]
theorem mk_ρ_inv {X : F C} : ⟦Hom.ρ_inv X⟧ = (ρ_ X).inv :=
  rfl

@[simp]
theorem mk_l_hom {X : F C} : ⟦Hom.l_hom X⟧ = (λ_ X).hom :=
  rfl

@[simp]
theorem mk_l_inv {X : F C} : ⟦Hom.l_inv X⟧ = (λ_ X).inv :=
  rfl

@[simp]
theorem tensor_eq_tensor {X Y : F C} : X.tensor Y = X ⊗ Y :=
  rfl

@[simp]
theorem unit_eq_unit : RawMonoidal.unit = 𝟙_ (F C) :=
  rfl


end
end RawMonoidal
end CategoryTheory

open CategoryTheory CategoryTheory.MonoidalCategory

namespace BrauerPrototype

universe v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (X : C) [ExactPairing X X]

/-- The cap equation determines the adjoint, using the two snake identities. -/
theorem cup_slide_of_cap_slide (a b : X ⟶ X)
    (h : b ▷ X ≫ ε_ X X = X ◁ a ≫ ε_ X X) :
    η_ X X ≫ a ▷ X = η_ X X ≫ X ◁ b := by
  letI : HasRightDual X := { rightDual := X, exact := inferInstance }
  have hb : b = aᘁ := by
    have hh := congrArg (tensorRightHomEquiv X X X (𝟙_ C)) h
    have h1 : (tensorRightHomEquiv X X X (𝟙_ C))
        (b ▷ X ≫ ε_ X X) = b ≫ (λ_ X).inv :=
      tensorRightHomEquiv_whiskerRight_comp_evaluation (X := X) b
    have h2 : (tensorRightHomEquiv X X X (𝟙_ C))
        (X ◁ a ≫ ε_ X X) = aᘁ ≫ (λ_ X).inv :=
      tensorRightHomEquiv_whiskerLeft_comp_evaluation a
    rw [h1, h2] at hh
    exact (cancel_mono (λ_ X).inv).mp hh
  rw [hb]
  exact (coevaluation_comp_rightAdjointMate a).symm

end BrauerPrototype

namespace CategoryTheory.RawMonoidal
open MonoidalCategory
variable {C : Type u}

instance strandExactPairing : ExactPairing (of : RawMonoidal C) of where
  coevaluation' := ⟦Hom.cup⟧
  evaluation' := ⟦Hom.cap⟧
  coevaluation_evaluation' := Quotient.sound HomEquiv.snakeRight
  evaluation_coevaluation' := Quotient.sound HomEquiv.snakeLeft

def tok (a : C) (p : Bool) : (of : RawMonoidal C) ⟶ of := ⟦Hom.token a p⟧

theorem cap_slide (a : C) (p : Bool) :
    tok a p ▷ of ≫ ε_ of of = of ◁ tok a (!p) ≫ ε_ of of :=
  Quotient.sound (HomEquiv.capToken a p)

/-- A derived equality in the syntax quotient; CUP slide is not a relation constructor. -/
theorem cup_slide (a : C) (p : Bool) :
    η_ of of ≫ tok a p ▷ of = η_ of of ≫ of ◁ tok a (!p) := by
  apply BrauerPrototype.cup_slide_of_cap_slide
  simpa using cap_slide a (!p)

def bubble (f : (of : RawMonoidal C) ⟶ of) : (unit : RawMonoidal C) ⟶ unit :=
  η_ of of ≫ f ▷ of ≫ ε_ of of

/-- Token cyclicity is derived inside the presented quotient. -/
theorem bubble_cyclic (f : (of : RawMonoidal C) ⟶ of) (a : C) (p : Bool) :
    bubble (f ≫ tok a p) = bubble (tok a p ≫ f) := by
  unfold bubble
  simp only [comp_whiskerRight, Category.assoc]
  rw [cap_slide]
  rw [← Category.assoc (f ▷ of) (of ◁ tok a (!p))]
  rw [← whisker_exchange]
  rw [Category.assoc, ← Category.assoc (η_ of of) (of ◁ tok a (!p))]
  rw [← cup_slide]
  simp only [Category.assoc]

/-- Free-module linearization: the commutator bubble is internally zero. -/
theorem linearized_commutator_zero (a b : C) (p q : Bool) :
    (Finsupp.single (bubble (tok a p ≫ tok b q)) (1 : ℂ) -
      Finsupp.single (bubble (tok b q ≫ tok a p)) 1 :
      (((unit : RawMonoidal C) ⟶ unit) →₀ ℂ)) = 0 := by
  rw [bubble_cyclic, sub_self]

/-- Every further relation-module quotient preserves the internally derived zero. -/
theorem commutator_zero_in_every_further_quotient (a b : C) (p q : Bool)
    (J : Submodule ℂ ((((unit : RawMonoidal C) ⟶ unit) →₀ ℂ))) :
    (Submodule.Quotient.mk
      (Finsupp.single (bubble (tok a p ≫ tok b q)) (1 : ℂ) -
       Finsupp.single (bubble (tok b q ≫ tok a p)) 1) :
      ((((unit : RawMonoidal C) ⟶ unit) →₀ ℂ) ⧸ J)) = 0 := by
  rw [linearized_commutator_zero]
  rfl

#print axioms cup_slide
#print axioms bubble_cyclic
#print axioms linearized_commutator_zero
#print axioms commutator_zero_in_every_further_quotient
end CategoryTheory.RawMonoidal
