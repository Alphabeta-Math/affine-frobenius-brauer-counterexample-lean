import Mathlib.LinearAlgebra.Eigenspace.Basic
import BrauerCounterexample.AffineFrobeniusBrauerPresentation

set_option maxHeartbeats 2000000

/-
The manuscript's §1 and Samchuck-Schnarch, arXiv:2403.09103v2,
Definition 4.3 (pp. 20–21), take a normal representative as chosen.
For the reviewed Lean value we construct this choice with a certified cut:
remove bottom pairs at their earliest second endpoint, order the through
strings, then reflect the top elimination. The component labels record
incidence, and the certificate bounds each bend and unordered crossing
exactly as the reviewed word predicates require. Rendering still uses
the compiled AffineFrobeniusBrauerPresentation's quotient operations.

The source allows a fixed ordering convention for bubble chains. The
reviewed renderer uses Multiset.toList for this choice. Its singleton
case below uses Multiset.toList_singleton, so the one-bubble calculation
preserves exactly the chosen label and its zero dot count.

ArXiv:2403.09103v2, Conjecture 4.4 (p. 21), claims these morphism sets
are bases for all allowed inputs. The manuscript's §4, steps 1–4, uses
A = ℂ[S₃] with linear inversion and identity-coefficient trace. The
allowed positive label (12) − (23) is a commutator. Internal token
cyclicity gives its undotted closure value zero, and the one-wire
decoration puts that value in the proposed set. The support below
supplies the membership calculation in step 2; the vanishing and
linear-independence obstruction are handled by the corresponding
endpoints. The literature report also records the two-dot variant.
-/

namespace DecoratedBrauerBand

abbrev Move (α : Type*) := (α × α) ⊕ α ⊕ α
abbrev Tile (α : Type*) := List α × List α × Move α
abbrev Word (α : Type*) := List (Tile α)

variable {α : Type*}

def inputWires : Move α → List α
  | .inl (a, b) => [a, b]
  | .inr (.inl a) => [a, a]
  | .inr (.inr _) => []

def outputWires : Move α → List α
  | .inl (a, b) => [b, a]
  | .inr (.inl _) => []
  | .inr (.inr a) => [a, a]

def beforeTile (tile : Tile α) : List α := (tile.1 ++ inputWires tile.2.2) ++ tile.2.1

def afterTile (tile : Tile α) : List α := (tile.1 ++ outputWires tile.2.2) ++ tile.2.1

def Connects (first last : List α) (word : Word α) : Prop :=
  (List.rec (motive := fun _ => List α → Prop)
    (fun here => here = last)
    (fun tile _ rest here => here = beforeTile tile ∧ rest (afterTile tile)) word) first

theorem connects_append {first middle last : List α} {u v : Word α}
    (hu : Connects first middle u) (hv : Connects middle last v) :
    Connects first last (u ++ v) := by
  induction u generalizing first with
  | nil => exact (show first = middle from hu).symm ▸ hv
  | cons tile word ih => exact ⟨hu.1, ih hu.2⟩

def swap (left right : List α) (a b : α) : Tile α := (left, right, .inl (a,b))
def cap (left right : List α) (a : α) : Tile α := (left, right, .inr (.inl a))

def flip (tile : Tile α) : Tile α :=
  (tile.1, tile.2.1, match tile.2.2 with
    | .inl (a,b) => .inl (b,a)
    | .inr (.inl a) => .inr (.inr a)
    | .inr (.inr a) => .inr (.inl a))

def Good (bottom top : α → Prop) (tile : Tile α) : Prop :=
  match tile.2.2 with
  | .inl (a,b) => a ≠ b
  | .inr (.inl a) => bottom a
  | .inr (.inr a) => top a

def IsCup (tile : Tile α) : Prop :=
  match tile.2.2 with
  | .inr (.inr _) => True
  | _ => False

def IsCap (tile : Tile α) : Prop :=
  match tile.2.2 with
  | .inr (.inl _) => True
  | _ => False

@[simp] theorem before_flip (tile : Tile α) : beforeTile (flip tile) = afterTile tile := by
  rcases tile with ⟨left, right, ⟨a,b⟩ | a | a⟩ <;> rfl

@[simp] theorem after_flip (tile : Tile α) : afterTile (flip tile) = beforeTile tile := by
  rcases tile with ⟨left, right, ⟨a,b⟩ | a | a⟩ <;> rfl

theorem connects_flip {first last : List α} {word : Word α}
    (h : Connects first last word) : Connects last first (word.reverse.map flip) := by
  induction word generalizing first with
  | nil => exact (show first = last from h).symm
  | cons tile word ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    exact connects_append (ih h.2) (by
      change afterTile tile = beforeTile (flip tile) ∧ afterTile (flip tile) = first
      simp only [before_flip, after_flip, h.1, and_self])

@[simp] theorem good_flip (bottom top : α → Prop) (tile : Tile α) :
    Good bottom top (flip tile) ↔ Good top bottom tile := by
  rcases tile with ⟨left, right, ⟨a,b⟩ | a | a⟩
  · exact ne_comm
  · rfl
  · rfl

@[simp] theorem isCap_flip (tile : Tile α) : IsCap (flip tile) ↔ IsCup tile := by
  rcases tile with ⟨left, right, ⟨a,b⟩ | a | a⟩ <;> rfl

-- Reversing a word preserves its bend and crossing events. A crossing uses
-- an unordered pair, so the encoding counts either orientation just once.
abbrev Event (α : Type*) := α ⊕ Finset α

def event [DecidableEq α] (tile : Tile α) : Event α :=
  match tile.2.2 with
  | .inl (a,b) => .inr {a,b}
  | .inr (.inl a) | .inr (.inr a) => .inl a

def footprint [DecidableEq α] : Event α → Finset α
  | .inl a => {a}
  | .inr ab => ab

@[simp] theorem event_flip [DecidableEq α] (tile : Tile α) :
    event (flip tile) = event tile := by
  rcases tile with ⟨left, right, ⟨a,b⟩ | a | a⟩
  · change Sum.inr ({b,a} : Finset α) = Sum.inr {a,b}
    congr 1
    ext x
    simp [or_comm]
  · rfl
  · rfl

theorem pair_eq_iff [DecidableEq α] (a b x y : α) :
    ({x,y} : Finset α) = {a,b} ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  constructor
  · intro h
    have hx : x = a ∨ x = b := by
      have hm : x ∈ ({x,y} : Finset α) := by simp
      rw [h] at hm
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have hy : y = a ∨ y = b := by
      have hm : y ∈ ({x,y} : Finset α) := by simp
      rw [h] at hm
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have ha : a = x ∨ a = y := by
      have hm : a ∈ ({a,b} : Finset α) := by simp
      rw [← h] at hm
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have hb : b = x ∨ b = y := by
      have hm : b ∈ ({a,b} : Finset α) := by simp
      rw [← h] at hm
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    grind
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · ext z
      simp [or_comm]

structure Certified [DecidableEq α] (bottom top : α → Prop) (w : Word α) : Prop where
  good : ∀ t ∈ w, Good bottom top t
  simple : (w.map event).Nodup

theorem certified_append [DecidableEq α] {bottom top : α → Prop} {u v : Word α}
    (hu : Certified bottom top u) (hv : Certified bottom top v)
    (h : ∀ e ∈ u.map event, e ∉ v.map event) : Certified bottom top (u ++ v) := by
  refine ⟨fun t ht => (List.mem_append.mp ht).elim (hu.good t) (hv.good t), ?_⟩
  rw [List.map_append]
  exact hu.simple.append hv.simple (List.disjoint_left.mpr h)

theorem certified_flip [DecidableEq α] {bottom top : α → Prop} {w : Word α}
    (h : Certified bottom top w) : Certified top bottom (w.reverse.map flip) := by
  constructor
  · intro t ht
    obtain ⟨tile, hm, rfl⟩ := List.mem_map.mp ht
    exact (good_flip _ _ _).2 (h.good tile (List.mem_reverse.mp hm))
  · simpa [List.map_map, Function.comp_def] using (List.nodup_reverse.mpr h.simple)

-- Sliding x across a list of distinct labels constructs a connected word.
-- Its event list records exactly the crossed labels, in the order traversed.
theorem slide [DecidableEq α] (bottom top : α → Prop) (x : α)
    (left between right : List α) (distinct : between.Nodup) (fresh : x ∉ between) :
    ∃ w : Word α,
      Connects (left ++ between ++ x :: right) (left ++ x :: between ++ right) w ∧
      Certified bottom top w ∧
      (∀ t ∈ w, ¬ IsCup t ∧ ¬ IsCap t) ∧
      (∀ e ∈ w.map event, ∃ b ∈ between, e = .inr {x,b}) := by
  induction between generalizing left with
  | nil => exact ⟨[], by simp [Connects], ⟨by simp, by simp⟩, by simp, by simp⟩
  | cons b between ih =>
    obtain ⟨w, hw, cert, straight, events⟩ := ih (left ++ [b])
      (List.nodup_cons.mp distinct).2 (fun hx => fresh (List.mem_cons_of_mem _ hx))
    have hxb : x ≠ b := fun h => fresh (h ▸ List.mem_cons_self)
    have hl : Connects (left ++ (b :: between) ++ x :: right)
        ((left ++ [b]) ++ x :: between ++ right) w := by
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hw
    refine ⟨w ++ [swap left (between ++ right) b x], connects_append hl ?_,
      certified_append cert ⟨?_, by simp⟩ ?_, ?_, ?_⟩
    · change (left ++ [b]) ++ x :: between ++ right =
        (left ++ [b,x]) ++ (between ++ right) ∧
        (left ++ [x,b]) ++ (between ++ right) = left ++ x :: (b :: between) ++ right
      simp only [List.append_assoc, List.cons_append, List.nil_append, and_self]
    · intro tile ht
      obtain rfl := List.mem_singleton.mp ht
      exact hxb.symm
    · intro e he he'
      obtain ⟨c, hc, rfl⟩ := events e he
      have hpair : ({x,c} : Finset α) = {b,x} := by
        simpa [swap, event, eq_comm] using he'
      rcases (pair_eq_iff _ _ _ _).mp hpair with h | h
      · exact hxb h.1
      · exact (List.nodup_cons.mp distinct).1 (h.2 ▸ hc)
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact straight _ ht
      · obtain rfl := List.mem_singleton.mp ht
        exact ⟨id, id⟩
    · intro e he
      rw [List.map_append] at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨c, hc, rfl⟩ := events e he
        exact ⟨c, List.mem_cons_of_mem _ hc, rfl⟩
      · have he' : e = .inr {b,x} := by simpa [swap, event] using he
        refine ⟨b, List.mem_cons_self, he'.trans ?_⟩
        congr 1
        ext z
        simp [or_comm]


theorem splitFirstRepeat (l : List α) (h : ¬ l.Nodup) :
    ∃ (x : α) (left between right : List α),
      l = left ++ x :: between ++ x :: right ∧ between.Nodup := by
  induction l using List.reverseRecOn with
  | nil => exact (h List.nodup_nil).elim
  | append_singleton l x ih =>
    by_cases hn : l.Nodup
    · have hx : x ∈ l := by
        by_contra hx
        exact h (hn.append (by simp) (by simpa [List.disjoint_left, eq_comm] using hx))
      obtain ⟨left, between, rfl⟩ := List.append_of_mem hx
      refine ⟨x, left, between, [], by simp [List.append_assoc], ?_⟩
      exact (List.nodup_append.mp hn).2.1.of_cons
    · obtain ⟨a, left, between, right, he, hb⟩ := ih hn
      exact ⟨a, left, between, right ++ [x], by rw [he]; simp [List.append_assoc], hb⟩

noncomputable def Remaining [DecidableEq α] (side : α → Prop) (l : List α) : List α :=
  l.filter (fun a => @decide (¬ side a) (Classical.propDecidable _))

def Multiplicities [DecidableEq α] (side : α → Prop) (l : List α) : Prop :=
  ∀ a, l.count a ≤ 2 ∧ (a ∈ l → (side a ↔ l.count a = 2))

def Swept [DecidableEq α] (side : α → Prop) (l : List α) (w : Word α) : Prop :=
  ∀ e ∈ w.map event, (∀ a ∈ footprint e, a ∈ l) ∧ ∃ a ∈ footprint e, side a

theorem remaining_nodup [DecidableEq α] (side : α → Prop) (l : List α)
    (hm : Multiplicities side l) : (Remaining side l).Nodup := by
  apply List.nodup_iff_count.mpr
  intro a
  by_cases ha : a ∈ Remaining side l
  · have hh : a ∈ l ∧ ¬side a := by simpa [Remaining] using ha
    unfold Remaining
    rw [List.count_filter (by simpa using hh.2)]
    have hb := (hm a).1
    have hne : l.count a ≠ 2 := fun h => hh.2 (((hm a).2 hh.1).2 h)
    omega
  · rw [List.count_eq_zero_of_not_mem ha]
    omega

-- The first repeated component can be capped after crossing distinct
-- intervening wires. Its absence from the shorter boundary keeps every one
-- of those events out of the recursive word.
theorem sweep [DecidableEq α] (side other : α → Prop) (l : List α)
    (hm : Multiplicities side l) :
    ∃ w : Word α,
      Connects l (Remaining side l) w ∧ Certified side other w ∧
      (∀ t ∈ w, ¬ IsCup t) ∧ Swept side l w := by
  classical
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    by_cases hn : l.Nodup
    · have he : Remaining side l = l := by
        apply List.filter_eq_self.mpr
        intro a ha
        have hb := List.nodup_iff_count.mp hn a
        have hne : ¬side a := fun h => by
          have he := ((hm a).2 ha).1 h
          omega
        simpa using hne
      exact ⟨[], he.symm, ⟨by simp, by simp⟩, by simp, by simp [Swept]⟩
    obtain ⟨a, left, between, right, rfl, distinct⟩ := splitFirstRepeat l hn
    let shorter := left ++ between ++ right
    have hlen : shorter.length < (left ++ a :: between ++ a :: right).length := by
      simp [shorter]
    have hcount (x : α) : (left ++ a :: between ++ a :: right).count x =
        shorter.count x + (if a = x then 2 else 0) := by
      by_cases hx : a = x
      · simp [shorter, List.count_append, hx]; omega
      · simp [shorter, List.count_append, hx]
    have hzero : shorter.count a = 0 := by
      have hbound := (hm a).1
      rw [hcount, ite_eq_left rfl] at hbound
      omega
    have hfresh : a ∉ shorter := List.count_eq_zero.mp hzero
    have hsub (x : α) (hx : x ∈ shorter) : x ∈ left ++ a :: between ++ a :: right := by
      simp only [shorter, List.mem_append, List.mem_cons] at hx ⊢
      tauto
    have hside : side a := by
      apply ((hm a).2 (by simp)).2
      rw [hcount, ite_eq_left rfl, hzero]
    have he : Remaining side (left ++ a :: between ++ a :: right) = Remaining side shorter := by
      simp [Remaining, shorter, List.filter_append, hside]
    have hshorter : Multiplicities side shorter := by
      intro x
      by_cases hx : a = x
      · subst x
        exact ⟨by simp [hzero], fun ha => (hfresh ha).elim⟩
      · have hc := hcount x
        rw [ite_eq_right hx, Nat.add_zero] at hc
        rw [← hc]
        exact ⟨(hm x).1, fun hx' => (hm x).2 (hsub x hx')⟩
    obtain ⟨w, hw, cw, nw, ew⟩ := ih shorter hlen hshorter
    obtain ⟨moves, hmoves, cmoves, nmoves, emoves⟩ :=
      slide side other a (left ++ [a]) between right distinct
        (fun h => hfresh (by simp [shorter, h]))
    let bend := cap left (between ++ right) a
    have hfirst : Connects (left ++ a :: between ++ a :: right)
        ((left ++ [a]) ++ a :: between ++ right) moves := by
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
        using hmoves
    have hbend : Connects ((left ++ [a]) ++ a :: between ++ right) shorter [bend] := by
      change (left ++ [a]) ++ a :: between ++ right = (left ++ [a,a]) ++ (between ++ right) ∧
        (left ++ []) ++ (between ++ right) = shorter
      simp [shorter, List.append_assoc]
    have hc : Certified side other [bend] := by
      refine ⟨?_, by simp⟩
      intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact hside
    have eBend : event bend = .inl a := rfl
    have ea (e : Event α) (he : e ∈ (moves ++ [bend]).map event) : a ∈ footprint e := by
      rw [List.map_append] at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨b, _, rfl⟩ := emoves e he
        simp [footprint]
      · simp only [List.map_cons, List.map_nil, List.mem_singleton, eBend] at he
        simp [he, footprint]
    have hdisj (e : Event α) (he : e ∈ (moves ++ [bend]).map event) :
        e ∉ w.map event := fun he' => hfresh ((ew e he').1 a (ea e he))
    refine ⟨(moves ++ [bend]) ++ w, ?_, certified_append (certified_append cmoves hc ?_) cw hdisj,
      ?_, ?_⟩
    · rw [he]
      exact connects_append (connects_append hfirst hbend) hw
    · intro e he he'
      obtain ⟨b, _, rfl⟩ := emoves e he
      simp [eBend] at he'
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · rcases List.mem_append.mp ht with ht | ht
        · exact (nmoves t ht).1
        · obtain rfl := List.mem_singleton.mp ht
          exact id
      · exact nw t ht
    · intro e he
      rw [List.map_append] at he
      rcases List.mem_append.mp he with hl | hr
      · refine ⟨?_, ⟨a, ea e hl, hside⟩⟩
        rw [List.map_append] at hl
        rcases List.mem_append.mp hl with hl | hl
        · obtain ⟨b, hb, rfl⟩ := emoves e hl
          intro x hx
          rcases (show x = a ∨ x = b by simpa [footprint] using hx) with rfl | rfl
          · simp
          · exact hsub _ (by simp [shorter, hb])
        · simp only [List.map_cons, List.map_nil, List.mem_singleton, eBend] at hl
          intro x hx
          have hxa : x = a := by simpa [hl, footprint] using hx
          simp [hxa]
      · exact ⟨fun x hx => hsub x ((ew e hr).1 x hx), (ew e hr).2⟩


def SupportedCrossings [DecidableEq α] (l : List α) (w : Word α) : Prop :=
  ∀ e ∈ w.map event, (∃ labels, e = .inr labels) ∧ ∀ a ∈ footprint e, a ∈ l

-- The next through string slides to its target position. The recursive word
-- acts after that position and cannot involve the string again.
theorem reorder [DecidableEq α] (bottom top : α → Prop) (left source target : List α)
    (hs : source.Nodup) (ht : target.Nodup) (hp : ∀ a, a ∈ source ↔ a ∈ target) :
    ∃ w : Word α, Connects (left ++ source) (left ++ target) w ∧
      Certified bottom top w ∧ (∀ t ∈ w, ¬ IsCup t ∧ ¬ IsCap t) ∧
      SupportedCrossings source w := by
  induction target generalizing left source with
  | nil =>
    have he : source = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => by simpa using (hp a).mp ha
    subst source
    exact ⟨[], rfl, ⟨by simp, by simp⟩, by simp, by simp [SupportedCrossings]⟩
  | cons a target ih =>
    have ha := (hp a).2 List.mem_cons_self
    obtain ⟨before, after, rfl⟩ := List.append_of_mem ha
    have hs' := List.nodup_append.mp hs
    have ht' := List.nodup_cons.mp ht
    have hbefore : a ∉ before := fun h => hs'.2.2 _ h _ List.mem_cons_self rfl
    have hafter : a ∉ after := (List.nodup_cons.mp hs'.2.1).1
    have hshort : (before ++ after).Nodup :=
      hs'.1.append (List.nodup_cons.mp hs'.2.1).2
        (List.disjoint_left.mpr fun b hb hba =>
          hs'.2.2 b hb b (List.mem_cons_of_mem _ hba) rfl)
    have hsub (b : α) (hb : b ∈ before ++ after) : b ∈ before ++ a :: after := by
      simp only [List.mem_append, List.mem_cons] at hb ⊢
      tauto
    have heq (b : α) : b ∈ before ++ after ↔ b ∈ target := by
      by_cases h : b = a
      · subst b
        simp [hbefore, hafter, ht'.1]
      · simpa only [List.mem_append, List.mem_cons, h, false_or] using hp b
    obtain ⟨u, hu, cu, nu, eu⟩ := slide bottom top a left before after hs'.1 hbefore
    obtain ⟨v, hv, cv, nv, ev⟩ := ih (left ++ [a]) (before ++ after) hshort ht'.2 heq
    have hu' : Connects (left ++ (before ++ a :: after)) (left ++ a :: (before ++ after)) u := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hu
    have hv' : Connects (left ++ a :: (before ++ after)) (left ++ a :: target) v := by
      simpa only [List.append_assoc, List.singleton_append] using hv
    refine ⟨u ++ v, connects_append hu' hv', certified_append cu cv ?_, ?_, ?_⟩
    · intro e he he'
      obtain ⟨b, _, rfl⟩ := eu e he
      have ha' := (ev _ he').2 a (by simp [footprint])
      simp [hbefore, hafter] at ha'
    · intro t ht
      exact (List.mem_append.mp ht).elim (nu t) (nv t)
    · intro e he
      rw [List.map_append] at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨b, hb, rfl⟩ := eu e he
        refine ⟨⟨_, rfl⟩, ?_⟩
        intro x hx
        rcases (show x = a ∨ x = b by simpa [footprint] using hx) with rfl | rfl
        · simp
        · exact List.mem_append_left _ hb
      · exact ⟨(ev e he).1, fun a ha => hsub _ ((ev e he).2 a ha)⟩

theorem mem_events_flip [DecidableEq α] {w : Word α} {e : Event α} :
    e ∈ (w.reverse.map flip).map event ↔ e ∈ w.map event := by
  simp [List.map_map, Function.comp_def]

theorem band [DecidableEq α] (bottom top : α → Prop) (bot upper : List α)
    (hb : Multiplicities bottom bot) (ht : Multiplicities top upper)
    (hTop : ∀ a ∈ bot, ¬top a)
    (hThrough : ∀ a, a ∈ Remaining bottom bot ↔ a ∈ Remaining top upper) :
    ∃ (middle : List α) (lower higher : Word α),
      Connects bot middle lower ∧ Connects middle upper higher ∧
      Certified bottom top (lower ++ higher) ∧
      (∀ t ∈ lower, ¬IsCup t) ∧ (∀ t ∈ higher, ¬IsCap t) := by
  obtain ⟨u, hu, cu, nu, eu⟩ := sweep bottom top bot hb
  obtain ⟨v, hv, cv, nv, ev⟩ := sweep top bottom upper ht
  obtain ⟨w, hw, cw, nw, ew⟩ := reorder bottom top [] _ _
    (remaining_nodup _ _ hb) (remaining_nodup _ _ ht) hThrough
  have hw' : Connects (Remaining bottom bot) (Remaining top upper) w := by simpa using hw
  have hc : Certified bottom top (u ++ w) := by
    apply certified_append cu cw
    intro e he he'
    obtain ⟨a, ha, hs⟩ := (eu e he).2
    have ht := (ew e he').2 a ha
    simp [Remaining, hs] at ht
  refine ⟨Remaining top upper, u ++ w, v.reverse.map flip,
    connects_append hu hw', connects_flip hv, certified_append hc (certified_flip cv) ?_, ?_, ?_⟩
  · intro e he he'
    obtain ⟨a, ha, hs⟩ := (ev e (mem_events_flip.mp he')).2
    rw [List.map_append] at he
    rcases List.mem_append.mp he with he | he
    · exact hTop a ((eu e he).1 a ha) hs
    · have ha' := (ew e he).2 a ha
      have hbot : a ∈ bot := (List.mem_filter.mp ha').1
      exact hTop a hbot hs
  · intro t ht
    exact (List.mem_append.mp ht).elim (nu t) (fun h => (nw t h).1)
  · intro t ht
    obtain ⟨tile, hm, rfl⟩ := List.mem_map.mp ht
    exact fun h => nv tile (List.mem_reverse.mp hm) ((isCap_flip tile).mp h)


abbrev Matching (r s : Nat) := {p : Equiv.Perm (Fin (r+s)) //
  Function.Involutive p ∧ ∀ i, p i ≠ i}

def component {r s : Nat} (m : Matching r s) (i : Fin (r+s)) :
    {j : Fin (r+s) // j < m.1 j} :=
  ⟨min i (m.1 i), by
    rcases lt_or_gt_of_ne (Ne.symm (m.2.2 i)) with h | h
    · rw [min_eq_left (le_of_lt h)]
      exact h
    · rw [min_eq_right (le_of_lt h), m.2.1 i]
      exact h⟩

def bottom {r s : Nat} (m : Matching r s) : List (Fin (r+s)) :=
  (List.finRange r).map (fun i => (component m (Fin.castAdd s i)).1)

def top {r s : Nat} (m : Matching r s) : List (Fin (r+s)) :=
  (List.finRange s).map (fun i => (component m (Fin.natAdd r i)).1)

def BottomPair {r s : Nat} (m : Matching r s) (a : Fin (r+s)) : Prop :=
  a < m.1 a ∧ a.val < r ∧ (m.1 a).val < r

def TopPair {r s : Nat} (m : Matching r s) (a : Fin (r+s)) : Prop :=
  a < m.1 a ∧ r ≤ a.val ∧ r ≤ (m.1 a).val

theorem component_eq_iff {r s : Nat} (m : Matching r s) (i a : Fin (r+s)) :
    (component m i).1 = a ↔ a < m.1 a ∧ (i = a ∨ i = m.1 a) := by
  constructor
  · intro h
    refine ⟨h ▸ (component m i).2, ?_⟩
    change min i (m.1 i) = a at h
    rcases le_total i (m.1 i) with hi | hi
    · exact Or.inl ((min_eq_left hi).symm.trans h)
    · rw [min_eq_right hi] at h
      exact Or.inr (by rw [← h, m.2.1 i])
  · rintro ⟨ha, rfl | hi⟩
    · exact min_eq_left ha.le
    · subst i
      change min (m.1 a) (m.1 (m.1 a)) = a
      rw [m.2.1 a, min_eq_right ha.le]

theorem count_two [DecidableEq α] (a b : α) (h : a ≠ b) (l : List α) :
    l.countP (fun j => decide (j = a ∨ j = b)) = l.count a + l.count b := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.countP_cons, ih]
    by_cases ha : x = a
    · subst x
      simp [h, Nat.add_right_comm]
    · by_cases hb : x = b
      · subst x
        simp [ha, Nat.add_assoc]
      · simp [ha, hb]

theorem count_component {r s : Nat} (m : Matching r s) (a : Fin (r+s))
    (l : List (Fin (r+s))) (hn : l.Nodup) :
    (l.map (fun j => (component m j).1)).count a =
      if a < m.1 a then (if a ∈ l then 1 else 0) + (if m.1 a ∈ l then 1 else 0) else 0 := by
  by_cases h : a < m.1 a
  · rw [ite_eq_left h, List.count_eq_countP, List.countP_map]
    calc
      _ = l.countP (fun j => decide (j = a ∨ j = m.1 a)) := by
        apply List.countP_congr
        intro j _
        simp [component_eq_iff, h]
      _ = _ := by rw [count_two _ _ (Ne.symm (m.2.2 a)), hn.count, hn.count]
  · rw [ite_eq_right h, List.count_eq_zero]
    intro hm
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hm
    exact h ((component_eq_iff m j a).mp hj).1

theorem boundary_counts {r s : Nat} (m : Matching r s) (a : Fin (r+s)) :
    (bottom m).count a =
      (if a < m.1 a then (if a.val < r then 1 else 0) + (if (m.1 a).val < r then 1 else 0) else 0) ∧
    (top m).count a =
      (if a < m.1 a then (if r ≤ a.val then 1 else 0) + (if r ≤ (m.1 a).val then 1 else 0) else 0) := by
  let lower := (List.finRange r).map (Fin.castAdd s)
  let upper := (List.finRange s).map (Fin.natAdd r)
  have hd : lower.Nodup := (List.nodup_finRange r).map (fun _ _ h => Fin.ext (congrArg (@Fin.val (r+s)) h))
  have hu : upper.Nodup := (List.nodup_finRange s).map (fun i j h => by
    have hv := congrArg Fin.val h
    change r + i.val = r + j.val at hv
    exact Fin.ext (Nat.add_left_cancel hv))
  have hmLower (j : Fin (r+s)) : j ∈ lower ↔ j.val < r := by
    simp only [lower, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact i.isLt
    · intro hj
      exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
  have hmUpper (j : Fin (r+s)) : j ∈ upper ↔ r ≤ j.val := by
    simp only [upper, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Nat.le_add_right r i.val
    · intro hj
      have hj' := j.isLt
      exact ⟨⟨j.val - r, by omega⟩, Fin.ext (Nat.add_sub_of_le hj)⟩
  constructor
  · simpa only [bottom, lower, List.map_map, Function.comp_def, hmLower] using count_component m a lower hd
  · simpa only [top, upper, List.map_map, Function.comp_def, hmUpper] using count_component m a upper hu

theorem matching_multiplicities {r s : Nat} (m : Matching r s) :
    Multiplicities (BottomPair m) (bottom m) ∧ Multiplicities (TopPair m) (top m) ∧
    (∀ a ∈ bottom m, ¬ TopPair m a) ∧
    (∀ a, a ∈ Remaining (BottomPair m) (bottom m) ↔ a ∈ Remaining (TopPair m) (top m)) := by
  constructor
  · intro a
    have h := (boundary_counts m a).1
    simp only [← List.count_pos_iff]
    by_cases h₀ : a < m.1 a <;> by_cases h₁ : a.val < r <;> by_cases h₂ : (m.1 a).val < r <;>
      simp [BottomPair, h₀, h₁, h₂] at h ⊢ <;> omega
  constructor
  · intro a
    have h := (boundary_counts m a).2
    simp only [← List.count_pos_iff]
    by_cases h₀ : a < m.1 a <;> by_cases h₁ : r ≤ a.val <;> by_cases h₂ : r ≤ (m.1 a).val <;>
      simp [TopPair, h₀, h₁, h₂] at h ⊢ <;> omega
  constructor
  · intro a hm ⟨h₀, h₁, h₂⟩
    have h := (boundary_counts m a).1
    simp [h₀, Nat.not_lt.mpr h₁, Nat.not_lt.mpr h₂] at h
    exact (List.count_eq_zero.mp h) hm
  · intro a
    have ⟨hb, ht⟩ := boundary_counts m a
    simp only [Remaining, List.mem_filter, decide_eq_true_eq]
    simp only [← List.count_pos_iff, hb, ht, BottomPair, TopPair, ← Nat.not_lt]
    by_cases h₀ : a < m.1 a <;> by_cases h₁ : a.val < r <;> by_cases h₂ : (m.1 a).val < r <;>
      simp [h₀, h₁, h₂]


def BendOn (a : α) (tile : Tile α) : Prop :=
  match tile.2.2 with
  | .inl _ => False
  | .inr (.inl b) => b = a
  | .inr (.inr b) => b = a

def CrossingOf (a b : α) (tile : Tile α) : Prop :=
  match tile.2.2 with
  | .inl (x,y) => (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  | .inr _ => False

def NormalWord {r s : Nat} (m : Matching r s) (word : Word (Fin (r+s))) : Prop :=
  (∀ tile ∈ word, Good (BottomPair m) (TopPair m) tile) ∧
  (∀ a : Fin (r+s), (word.filter (fun tile =>
    @decide (BendOn a tile) (Classical.propDecidable _))).length ≤ 1) ∧
  (∀ a b : Fin (r+s), (word.filter (fun tile =>
    @decide (CrossingOf a b tile) (Classical.propDecidable _))).length ≤ 1)

def InBand (lower upper : Word α) : Prop :=
  (∀ tile ∈ lower, ¬ IsCup tile) ∧ (∀ tile ∈ upper, ¬ IsCap tile)

theorem filter_length_event [DecidableEq α] (word : Word α) (P : Tile α → Prop) (e : Event α)
    (h : ∀ t, P t ↔ event t = e) :
    (word.filter (fun t => @decide (P t) (Classical.propDecidable _))).length =
      (word.map event).count e := by
  rw [← List.countP_eq_length_filter, List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro t _
  simpa using h t

theorem normal_of_certified {r s : Nat} (m : Matching r s) (word : Word (Fin (r+s)))
    (h : Certified (BottomPair m) (TopPair m) word) : NormalWord m word := by
  refine ⟨h.good, ?_, ?_⟩
  · intro a
    rw [filter_length_event word (BendOn a) (.inl a) (by
      rintro ⟨left, right, ⟨x,y⟩ | b | b⟩ <;> simp [BendOn, event])]
    exact List.nodup_iff_count.mp h.simple _
  · intro a b
    rw [filter_length_event word (CrossingOf a b) (.inr {a,b}) (by
      rintro ⟨left, right, ⟨x,y⟩ | c | c⟩
      · simpa only [CrossingOf, event, Sum.inr.injEq] using (pair_eq_iff a b x y).symm
      · simp [CrossingOf, event]
      · simp [CrossingOf, event])]
    exact List.nodup_iff_count.mp h.simple _

end DecoratedBrauerBand

/--
The manuscript's §1 and arXiv:2403.09103v2, Definition 4.3 choose one
normal representative per matching. The typed renderer needs the choice
to be witnessed by a word with a common band, so we construct that word
by two sweeps and a through-string reordering. The certificate proves
the source's bounds on bends and crossings in the exact tile encoding.
-/
theorem decoratedBrauerMatchingSet_existsBand (r s : Nat)
    (m : DecoratedBrauerBand.Matching r s) :
    ∃ (middle : List (Fin (r+s))) (lower upper : DecoratedBrauerBand.Word (Fin (r+s))),
      DecoratedBrauerBand.Connects (DecoratedBrauerBand.bottom m) middle lower ∧
      DecoratedBrauerBand.Connects middle (DecoratedBrauerBand.top m) upper ∧
      DecoratedBrauerBand.NormalWord m (lower ++ upper) ∧
      DecoratedBrauerBand.InBand lower upper := by
  open DecoratedBrauerBand in
  obtain ⟨hb, ht, hd, hp⟩ := matching_multiplicities m
  obtain ⟨middle, lower, upper, hlow, hupp, hc, hbend⟩ :=
    DecoratedBrauerBand.band _ _ _ _ hb ht hd hp
  exact ⟨middle, lower, upper, hlow, hupp, DecoratedBrauerBand.normal_of_certified m _ hc, hbend⟩

namespace DecoratedBrauerBand

theorem no_cup_on_one {a : α} {last : List α} {word : Word α}
    (h : Connects [a] last word) (hCup : ∀ t ∈ word, ¬ IsCup t) : word = [] := by
  cases word with
  | nil => rfl
  | cons tile word =>
    obtain ⟨left, right, ⟨x,y⟩ | x | x⟩ := tile
    · have hk := congrArg List.length h.1
      simp [beforeTile, inputWires] at hk
      omega
    · have hk := congrArg List.length h.1
      simp [beforeTile, inputWires] at hk
      omega
    · exact (hCup _ List.mem_cons_self trivial).elim

theorem top_pair_one_false (m : Matching 1 1) (a : Fin 2) : ¬ TopPair m a := by
  rintro ⟨_, ha, hb⟩
  have h₁ := a.isLt
  have h₂ := (m.1 a).isLt
  exact m.2.2 a (Fin.ext (by omega))

theorem boundary_one (m : Matching 1 1) :
    m.1 (0 : Fin 2) = 1 ∧ m.1 (1 : Fin 2) = 0 := by
  have h : m.1 (0 : Fin 2) = 1 := by
    have h₁ := (m.1 (0 : Fin 2)).isLt
    have h₂ : (m.1 (0 : Fin 2)).val ≠ 0 :=
      fun h => m.2.2 0 (Fin.ext h)
    exact Fin.ext (by change (m.1 (0 : Fin 2)).val = 1; omega)
  exact ⟨h, h ▸ m.2.1 (0 : Fin 2)⟩

theorem bottom_top_one (m : Matching 1 1) : bottom m = [0] ∧ top m = [0] := by
  obtain ⟨h₀, h₁⟩ := boundary_one m
  change [min (0 : Fin 2) (m.1 0)] = [0] ∧ [min (1 : Fin 2) (m.1 1)] = [0]
  rw [h₀, h₁]
  decide

theorem halves_one (m : Matching 1 1) (middle : List (Fin 2)) (lower upper : Word (Fin 2))
    (hlower : Connects (bottom m) middle lower) (hupper : Connects middle (top m) upper)
    (hnormal : NormalWord m (lower ++ upper)) (hband : InBand lower upper) :
    lower = [] ∧ upper = [] ∧ middle = bottom m := by
  have hbot := (bottom_top_one m).1
  have hlow : lower = [] := no_cup_on_one (hbot ▸ hlower) hband.1
  subst lower
  have hmid : middle = bottom m := (show bottom m = middle from hlower).symm
  subst middle
  refine ⟨rfl, no_cup_on_one (hbot ▸ hupper) ?_, rfl⟩
  intro tile ht hc
  have hg := hnormal.1 tile (List.mem_append_right [] ht)
  obtain ⟨left, right, ⟨x,y⟩ | x | x⟩ := tile
  · exact hc
  · exact hc
  · exact top_pair_one_false m x hg

end DecoratedBrauerBand

/--
The manuscript uses the through matching at (1,1). Its only connected
normal word is empty. This computation uses the membership certificate
and works with the source operations supplied symbolically, so the
quotient implementation stays behind the indexed operations. The source
unit laws remove the empty matching layers and the zero dot powers.
In the downstream zero-bubble case, tensor bilinearity and composition
bilinearity identify the displayed composite with the zero morphism.
-/
theorem decoratedBrauerMatchingSet_oneWire : (∀ (K : Type*) (A : Type*) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
  (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type*),
  let Eigenspace (eigenvalue : K) : _root_.Submodule K A :=
    _root_.Module.End.eigenspace F.2.2.1 eigenvalue
  ∀ (BPlus : _root_.Module.Basis JPlus K (Eigenspace 1))
    (BMinus : _root_.Module.Basis JMinus K (Eigenspace (-1)))
    (_plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (BPlus i : A) ∈ F.1 p)
    (_minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (BMinus i : A) ∈ F.1 p),
  let r : _root_.Nat := 1
  let s : _root_.Nat := 1
  let Endpoint := _root_.Fin (r + s)
  let Matching := {p : _root_.Equiv.Perm Endpoint //
    _root_.Function.Involutive p ∧ ∀ i : Endpoint, p i ≠ i}
  let StringOf (m : Matching) := {i : Endpoint // i < m.1 i}
  let component (m : Matching) (i : Endpoint) : StringOf m :=
    ⟨_root_.Min.min i (m.1 i), by
      rcases _root_.lt_or_gt_of_ne (_root_.Ne.symm (m.2.2 i)) with h | h
      · rw [_root_.min_eq_left (_root_.le_of_lt h)]
        exact h
      · rw [_root_.min_eq_right (_root_.le_of_lt h), m.2.1 i]
        exact h⟩
  let bottom (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange r).map (fun i => (component m (_root_.Fin.castAdd s i)).1)
  let top (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange s).map (fun i => (component m (_root_.Fin.natAdd r i)).1)
  -- A horizontal cut records the component of each wire, in left-to-right order.
  -- A tile swaps adjacent wires, caps adjacent wires, or creates a cup.
  let Move := (Endpoint × Endpoint) ⊕ Endpoint ⊕ Endpoint
  let Tile := _root_.List Endpoint × _root_.List Endpoint × Move
  let inputWires : Move → _root_.List Endpoint :=
    fun
    | .inl (a, b) => [a, b]
    | .inr (.inl a) => [a, a]
    | .inr (.inr _) => []
  let outputWires : Move → _root_.List Endpoint :=
    fun
    | .inl (a, b) => [b, a]
    | .inr (.inl _) => []
    | .inr (.inr a) => [a, a]
  let beforeTile (tile : Tile) : _root_.List Endpoint :=
    (tile.1 ++ inputWires tile.2.2) ++ tile.2.1
  let afterTile (tile : Tile) : _root_.List Endpoint :=
    (tile.1 ++ outputWires tile.2.2) ++ tile.2.1
  let connects (first last : _root_.List Endpoint) (word : _root_.List Tile) : Prop :=
    (_root_.List.rec (motive := fun _ => _root_.List Endpoint → Prop)
      (fun here => here = last)
      (fun tile _ rest here => here = beforeTile tile ∧ rest (afterTile tile)) word) first
  let bendOn (a : Endpoint) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl _ => False
    | .inr (.inl b) => b = a
    | .inr (.inr b) => b = a
  let crossingOf (a b : Endpoint) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl (x, y) => (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    | .inr _ => False
  let allowedTile (m : Matching) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl (a, b) => a ≠ b
    | .inr (.inl a) => a < m.1 a ∧ a.val < r ∧ (m.1 a).val < r
    | .inr (.inr a) => a < m.1 a ∧ r ≤ a.val ∧ r ≤ (m.1 a).val
  let NormalWord (m : Matching) (word : _root_.List Tile) : Prop :=
    (∀ tile ∈ word, allowedTile m tile) ∧
    (∀ a : Endpoint, (word.filter (fun tile =>
      @_root_.Decidable.decide (bendOn a tile) (_root_.Classical.propDecidable _))).length ≤ 1) ∧
    (∀ a b : Endpoint, (word.filter (fun tile =>
      @_root_.Decidable.decide (crossingOf a b tile) (_root_.Classical.propDecidable _))).length ≤ 1)
  let Label := JPlus ⊕ JMinus
  let labelValue : Label → A := fun
    | .inl i => BPlus i
    | .inr i => BMinus i
  let Mark := Label × _root_.Nat
  let Bubble := {mark : Mark //
    match mark.1 with
    | .inl _ => _root_.Even mark.2
    | .inr _ => _root_.Odd mark.2}
  let isCup (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inr _) => True
    | _ => False
  let isCap (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inl _) => True
    | _ => False
  let InBand (lower upper : _root_.List Tile) : Prop :=
    (∀ tile ∈ lower, ¬ isCup tile) ∧ (∀ tile ∈ upper, ¬ isCap tile)
  -- The chosen representative includes a cut with all caps below and all cups above.
  let Representative (m : Matching) :=
    Σ middle : _root_.List Endpoint,
      {halves : _root_.List Tile × _root_.List Tile //
        connects (bottom m) middle halves.1 ∧ connects middle (top m) halves.2 ∧
        NormalWord m (halves.1 ++ halves.2) ∧ InBand halves.1 halves.2}
  -- Decorations allow every source cut in the chosen word.
  let Decorations (m : Matching) (rep : Representative m) :=
    Σ _marks : StringOf m → Mark, Σ bubbles : _root_.List Bubble, Σ middle : _root_.List Endpoint,
      {halves : _root_.List Tile × _root_.List Tile //
        rep.2.1.1 ++ rep.2.1.2 = halves.1 ++ halves.2 ∧
        connects (bottom m) middle halves.1 ∧ connects middle (top m) halves.2 ∧
        (bubbles ≠ [] → InBand halves.1 halves.2)}
  let atBand (m : Matching) (rep : Representative m)
      (marks : StringOf m → Mark) (bubbles : _root_.List Bubble) : Decorations m rep :=
    ⟨marks, bubbles, rep.1, rep.2.1,
      rfl, rep.2.2.1, rep.2.2.2.1, fun _ => rep.2.2.2.2.2⟩
  let Diagram (representative : ∀ m : Matching, Representative m) :=
    Σ m : Matching, Decorations m (representative m)
  let renderIn {H : _root_.Nat × _root_.Nat → Type _}
      (identity : ∀ n : _root_.Nat, H (n, n))
      (cup : H (0, 2)) (cap : H (2, 0)) (cross : H (2, 2)) (dot : H (1, 1))
      (token : A → H (1, 1))
      (stack : ∀ {a b c : _root_.Nat}, H (a, b) → H (b, c) → H (a, c))
      (tensor : ∀ {a b c d : _root_.Nat}, H (a, b) → H (c, d) → H (a + c, b + d))
      (representative : ∀ m : Matching, Representative m)
      (d : Diagram representative) : H (r, s) :=
    let shift {a b c d : _root_.Nat} (h : a = c) (k : b = d) (f : H (a, b)) : H (c, d) :=
      _root_.Eq.mp (_root_.congrArg (fun n => H (n, d)) h)
        (_root_.Eq.mp (_root_.congrArg (fun n => H (a, n)) k) f)
    let frame {a b : _root_.Nat} (left right : _root_.List Endpoint) (f : H (a, b)) :
        H (left.length + a + right.length, left.length + b + right.length) :=
      tensor (tensor (identity left.length) f) (identity right.length)
    let width (left wires right : _root_.List Endpoint) :
        left.length + wires.length + right.length = ((left ++ wires) ++ right).length := by
      simp only [_root_.List.length_append]
    let drawTile (tile : Tile) : H ((beforeTile tile).length, (afterTile tile).length) :=
      match tile with
      | (left, right, .inl (a, b)) =>
        shift (width left [a, b] right) (width left [b, a] right) (frame left right cross)
      | (left, right, .inr (.inl a)) =>
        shift (width left [a, a] right) (width left [] right) (frame left right cap)
      | (left, right, .inr (.inr a)) =>
        shift (width left [] right) (width left [a, a] right) (frame left right cup)
    let drawWord (last : _root_.List Endpoint) (word : _root_.List Tile) :
        ∀ first : _root_.List Endpoint, connects first last word → H (first.length, last.length) :=
      _root_.List.rec (motive := fun word =>
        ∀ first : _root_.List Endpoint, connects first last word → H (first.length, last.length))
        (fun first h => shift (_root_.congrArg _root_.List.length h.symm) rfl (identity last.length))
        (fun tile _ drawRest first h =>
          stack (shift (_root_.congrArg _root_.List.length h.1.symm) rfl (drawTile tile))
            (drawRest (afterTile tile) h.2)) word
    let dotPower : _root_.Nat → H (1, 1) :=
      _root_.Nat.rec (identity 1) (fun _ power => stack power dot)
    let tokenWithDots (mark : Mark) : H (1, 1) :=
      stack (token (labelValue mark.1)) (dotPower mark.2)
    let row : ∀ n : _root_.Nat, (_root_.Fin n → H (1, 1)) → H (n, n) :=
      _root_.Nat.rec (fun _ => identity 0)
        (fun n preceding atPosition =>
          tensor (preceding (fun i => atPosition i.castSucc)) (atPosition (_root_.Fin.last n)))
    let bubbleMorphism (b : Bubble) : H (0, 0) :=
      stack (stack cup (tensor (identity 1) (tokenWithDots b.1))) cap
    let bubbleRow (bubbles : _root_.List Bubble) : H (0, 0) :=
      bubbles.foldr (fun b rest => tensor (bubbleMorphism b) rest) (identity 0)
    let m := d.1
    let marks := d.2.1
    -- Definition 4.3 permits a fixed order for each bubble chain.
    -- Multiset.toList chooses one list per permutation class, retaining multiplicities.
    let bubbles : _root_.List Bubble :=
      _root_.Multiset.toList (d.2.2.1 : _root_.Multiset Bubble)
    let middle := d.2.2.2.1
    let halves := d.2.2.2.2
    let lowerMarks : H (r, r) := row r (fun i =>
      let j := _root_.Fin.castAdd s i
      let partner := m.1 j
      if r ≤ partner.val ∨ partner < j then tokenWithDots (marks (component m j))
      else identity 1)
    let upperMarks : H (s, s) := row s (fun i =>
      let j := _root_.Fin.natAdd r i
      let partner := m.1 j
      if r ≤ partner.val ∧ j < partner then tokenWithDots (marks (component m j))
      else identity 1)
    let lowerWord : H (r, middle.length) :=
      shift (by simp [bottom]) rfl (drawWord middle halves.1.1 (bottom m) halves.2.2.1)
    let upperWord : H (middle.length, s) :=
      shift rfl (by simp [top]) (drawWord (top m) halves.1.2 middle halves.2.2.2.1)
    stack (stack (stack (stack lowerMarks lowerWord)
      (tensor (identity middle.length) (bubbleRow bubbles))) upperWord) upperMarks
  ∀ {H : Nat × Nat → Type*}
    (identity : ∀ n : Nat, H (n,n))
    (cup : H (0,2)) (cap : H (2,0)) (cross : H (2,2)) (dot : H (1,1))
    (token : A → H (1,1))
    (stack : ∀ {a b c : Nat}, H (a,b) → H (b,c) → H (a,c))
    (tensor : ∀ {a b c d : Nat}, H (a,b) → H (c,d) → H (a+c,b+d))
    (representative : ∀ m : Matching, Representative m)
    (render : Diagram representative → H (1,1)) (D : Set (H (1,1)))
    (_agrees : ∀ d, render d = renderIn (H := H) identity cup cap cross dot token
      (@stack) (@tensor) representative d)
    (_admits : ∀ (m : Matching) (marks : StringOf m → Mark) (bubbles : List Bubble),
      render ⟨m, atBand m (representative m) marks bubbles⟩ ∈ D)
    (_stackId : ∀ f : H (1,1), stack f (identity 1) = f)
    (_idTensor : ∀ f : H (1,1), tensor (identity 0) f = f)
    (_tensorId : ∀ b : H (0,0), tensor b (identity 0) = b)
    (iOpen iBubble : JPlus),
    let b := stack (stack cup (tensor (identity 1) (token (BPlus iBubble)))) cap
    stack (token (BPlus iOpen)) (tensor (identity 1) b) ∈ D
) := by
  classical
  intro K A _ _ _ F JPlus JMinus Eigenspace BPlus BMinus plusHomogeneous minusHomogeneous r s
    Endpoint Matching StringOf component bottom top Move Tile inputWires outputWires
    beforeTile afterTile connects bendOn crossingOf allowedTile NormalWord
    Label labelValue Mark Bubble isCup isCap InBand Representative Decorations atBand Diagram renderIn
    H identity cup cap cross dot token stack tensor representative render D agrees admits
    stackId idTensor tensorId iOpen iBubble b
  let canonical (m : Matching) : Representative m :=
    ⟨bottom m, ⟨([], []), rfl, (DecoratedBrauerBand.bottom_top_one m).1.trans
      (DecoratedBrauerBand.bottom_top_one m).2.symm,
      by simp [NormalWord], by simp [InBand]⟩⟩
  have hRepresentative : representative = canonical := by
    funext m
    generalize representative m = rep
    rcases rep with ⟨middle, ⟨⟨lower, upper⟩, hlower, hupper, hnormal, hband⟩⟩
    obtain ⟨h₁, h₂, h₃⟩ :=
      DecoratedBrauerBand.halves_one m middle lower upper hlower hupper hnormal hband
    subst lower
    subst upper
    subst middle
    rfl
  subst representative
  let m : Matching := ⟨Equiv.swap (0 : Fin 2) 1, Equiv.swap_apply_self _ _, by decide⟩
  let marks : StringOf m → Mark := fun _ => (.inl iOpen, 0)
  let bubble : Bubble := ⟨(.inl iBubble, 0), ⟨0, rfl⟩⟩
  have hbubble : (↑([bubble] : List Bubble) : Multiset Bubble).toList = [bubble] :=
    Multiset.toList_singleton bubble
  have hlow : 1 ≤ (m.1 (Fin.castAdd 1 (Fin.last 0))).val ∨
      m.1 (Fin.castAdd 1 (Fin.last 0)) < Fin.castAdd 1 (Fin.last 0) := by decide
  have hupp : ¬ (1 ≤ (m.1 (Fin.natAdd 1 (Fin.last 0))).val ∧
      Fin.natAdd 1 (Fin.last 0) < m.1 (Fin.natAdd 1 (Fin.last 0))) := by decide
  have hmem := admits m marks [bubble]
  rw [agrees] at hmem
  have hr : renderIn (H := H) identity cup cap cross dot token (@stack) (@tensor) canonical
      ⟨m, atBand m (canonical m) marks [bubble]⟩ =
        stack (token (BPlus iOpen)) (tensor (identity 1) b) := by
    simp only [renderIn, atBand, canonical, hbubble, marks, bubble, labelValue, b, List.foldr]
    change
      stack (stack (stack (stack
        (tensor (identity 0)
          (if 1 ≤ (m.1 (Fin.castAdd 1 (Fin.last 0))).val ∨
              m.1 (Fin.castAdd 1 (Fin.last 0)) < Fin.castAdd 1 (Fin.last 0)
            then stack (token (BPlus iOpen)) (identity 1) else identity 1))
        (identity 1))
        (tensor (identity 1)
          (tensor (stack (stack cup (tensor (identity 1)
            (stack (token (BPlus iBubble)) (identity 1)))) cap) (identity 0))))
        (identity 1))
        (tensor (identity 0)
          (if 1 ≤ (m.1 (Fin.natAdd 1 (Fin.last 0))).val ∧
              Fin.natAdd 1 (Fin.last 0) < m.1 (Fin.natAdd 1 (Fin.last 0))
            then stack (token (BPlus iOpen)) (identity 1) else identity 1)) =
        stack (token (BPlus iOpen)) (tensor (identity 1) b)
    simp only [ite_eq_left hlow, ite_eq_right hupp, stackId, idTensor, tensorId, b]
  exact hr ▸ hmem

noncomputable def DecoratedBrauerMatchingSet : (∀ (K : Type*) (A : Type*) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
  (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type*),
  let Eigenspace (eigenvalue : K) : _root_.Submodule K A :=
    _root_.Module.End.eigenspace F.2.2.1 eigenvalue
  ∀ (BPlus : _root_.Module.Basis JPlus K (Eigenspace 1))
    (BMinus : _root_.Module.Basis JMinus K (Eigenspace (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (BPlus i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (BMinus i : A) ∈ F.1 p)
    (r s : _root_.Nat),
  let Endpoint := _root_.Fin (r + s)
  let Matching := {p : _root_.Equiv.Perm Endpoint //
    _root_.Function.Involutive p ∧ ∀ i : Endpoint, p i ≠ i}
  let StringOf (m : Matching) := {i : Endpoint // i < m.1 i}
  let component (m : Matching) (i : Endpoint) : StringOf m :=
    ⟨_root_.Min.min i (m.1 i), by
      rcases _root_.lt_or_gt_of_ne (_root_.Ne.symm (m.2.2 i)) with h | h
      · rw [_root_.min_eq_left (_root_.le_of_lt h)]
        exact h
      · rw [_root_.min_eq_right (_root_.le_of_lt h), m.2.1 i]
        exact h⟩
  let bottom (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange r).map (fun i => (component m (_root_.Fin.castAdd s i)).1)
  let top (m : Matching) : _root_.List Endpoint :=
    (_root_.List.finRange s).map (fun i => (component m (_root_.Fin.natAdd r i)).1)
  -- A horizontal cut records the component of each wire, in left-to-right order.
  -- A tile swaps adjacent wires, caps adjacent wires, or creates a cup.
  let Move := (Endpoint × Endpoint) ⊕ Endpoint ⊕ Endpoint
  let Tile := _root_.List Endpoint × _root_.List Endpoint × Move
  let inputWires : Move → _root_.List Endpoint :=
    fun
    | .inl (a, b) => [a, b]
    | .inr (.inl a) => [a, a]
    | .inr (.inr _) => []
  let outputWires : Move → _root_.List Endpoint :=
    fun
    | .inl (a, b) => [b, a]
    | .inr (.inl _) => []
    | .inr (.inr a) => [a, a]
  let beforeTile (tile : Tile) : _root_.List Endpoint :=
    (tile.1 ++ inputWires tile.2.2) ++ tile.2.1
  let afterTile (tile : Tile) : _root_.List Endpoint :=
    (tile.1 ++ outputWires tile.2.2) ++ tile.2.1
  let connects (first last : _root_.List Endpoint) (word : _root_.List Tile) : Prop :=
    (_root_.List.rec (motive := fun _ => _root_.List Endpoint → Prop)
      (fun here => here = last)
      (fun tile _ rest here => here = beforeTile tile ∧ rest (afterTile tile)) word) first
  let bendOn (a : Endpoint) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl _ => False
    | .inr (.inl b) => b = a
    | .inr (.inr b) => b = a
  let crossingOf (a b : Endpoint) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl (x, y) => (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    | .inr _ => False
  let allowedTile (m : Matching) (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inl (a, b) => a ≠ b
    | .inr (.inl a) => a < m.1 a ∧ a.val < r ∧ (m.1 a).val < r
    | .inr (.inr a) => a < m.1 a ∧ r ≤ a.val ∧ r ≤ (m.1 a).val
  let NormalWord (m : Matching) (word : _root_.List Tile) : Prop :=
    (∀ tile ∈ word, allowedTile m tile) ∧
    (∀ a : Endpoint, (word.filter (fun tile =>
      @_root_.Decidable.decide (bendOn a tile) (_root_.Classical.propDecidable _))).length ≤ 1) ∧
    (∀ a b : Endpoint, (word.filter (fun tile =>
      @_root_.Decidable.decide (crossingOf a b tile) (_root_.Classical.propDecidable _))).length ≤ 1)
  let Label := JPlus ⊕ JMinus
  let labelValue : Label → A := fun
    | .inl i => BPlus i
    | .inr i => BMinus i
  let Mark := Label × _root_.Nat
  let Bubble := {mark : Mark //
    match mark.1 with
    | .inl _ => _root_.Even mark.2
    | .inr _ => _root_.Odd mark.2}
  let isCup (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inr _) => True
    | _ => False
  let isCap (tile : Tile) : Prop :=
    match tile.2.2 with
    | .inr (.inl _) => True
    | _ => False
  let InBand (lower upper : _root_.List Tile) : Prop :=
    (∀ tile ∈ lower, ¬ isCup tile) ∧ (∀ tile ∈ upper, ¬ isCap tile)
  -- The chosen representative includes a cut with all caps below and all cups above.
  let Representative (m : Matching) :=
    Σ middle : _root_.List Endpoint,
      {halves : _root_.List Tile × _root_.List Tile //
        connects (bottom m) middle halves.1 ∧ connects middle (top m) halves.2 ∧
        NormalWord m (halves.1 ++ halves.2) ∧ InBand halves.1 halves.2}
  -- Decorations allow every source cut in the chosen word.
  let Decorations (m : Matching) (rep : Representative m) :=
    Σ marks : StringOf m → Mark, Σ bubbles : _root_.List Bubble, Σ middle : _root_.List Endpoint,
      {halves : _root_.List Tile × _root_.List Tile //
        rep.2.1.1 ++ rep.2.1.2 = halves.1 ++ halves.2 ∧
        connects (bottom m) middle halves.1 ∧ connects middle (top m) halves.2 ∧
        (bubbles ≠ [] → InBand halves.1 halves.2)}
  let atBand (m : Matching) (rep : Representative m)
      (marks : StringOf m → Mark) (bubbles : _root_.List Bubble) : Decorations m rep :=
    ⟨marks, bubbles, rep.1, rep.2.1,
      rfl, rep.2.2.1, rep.2.2.2.1, fun _ => rep.2.2.2.2.2⟩
  let Diagram (representative : ∀ m : Matching, Representative m) :=
    Σ m : Matching, Decorations m (representative m)
  let renderIn {H : _root_.Nat × _root_.Nat → Type _}
      (identity : ∀ n : _root_.Nat, H (n, n))
      (cup : H (0, 2)) (cap : H (2, 0)) (cross : H (2, 2)) (dot : H (1, 1))
      (token : A → H (1, 1))
      (stack : ∀ {a b c : _root_.Nat}, H (a, b) → H (b, c) → H (a, c))
      (tensor : ∀ {a b c d : _root_.Nat}, H (a, b) → H (c, d) → H (a + c, b + d))
      (representative : ∀ m : Matching, Representative m)
      (d : Diagram representative) : H (r, s) :=
    let shift {a b c d : _root_.Nat} (h : a = c) (k : b = d) (f : H (a, b)) : H (c, d) :=
      _root_.Eq.mp (_root_.congrArg (fun n => H (n, d)) h)
        (_root_.Eq.mp (_root_.congrArg (fun n => H (a, n)) k) f)
    let frame {a b : _root_.Nat} (left right : _root_.List Endpoint) (f : H (a, b)) :
        H (left.length + a + right.length, left.length + b + right.length) :=
      tensor (tensor (identity left.length) f) (identity right.length)
    let width (left wires right : _root_.List Endpoint) :
        left.length + wires.length + right.length = ((left ++ wires) ++ right).length := by
      simp only [_root_.List.length_append]
    let drawTile (tile : Tile) : H ((beforeTile tile).length, (afterTile tile).length) :=
      match tile with
      | (left, right, .inl (a, b)) =>
        shift (width left [a, b] right) (width left [b, a] right) (frame left right cross)
      | (left, right, .inr (.inl a)) =>
        shift (width left [a, a] right) (width left [] right) (frame left right cap)
      | (left, right, .inr (.inr a)) =>
        shift (width left [] right) (width left [a, a] right) (frame left right cup)
    let drawWord (last : _root_.List Endpoint) (word : _root_.List Tile) :
        ∀ first : _root_.List Endpoint, connects first last word → H (first.length, last.length) :=
      _root_.List.rec (motive := fun word =>
        ∀ first : _root_.List Endpoint, connects first last word → H (first.length, last.length))
        (fun first h => shift (_root_.congrArg _root_.List.length h.symm) rfl (identity last.length))
        (fun tile _ drawRest first h =>
          stack (shift (_root_.congrArg _root_.List.length h.1.symm) rfl (drawTile tile))
            (drawRest (afterTile tile) h.2)) word
    let dotPower : _root_.Nat → H (1, 1) :=
      _root_.Nat.rec (identity 1) (fun _ power => stack power dot)
    let tokenWithDots (mark : Mark) : H (1, 1) :=
      stack (token (labelValue mark.1)) (dotPower mark.2)
    let row : ∀ n : _root_.Nat, (_root_.Fin n → H (1, 1)) → H (n, n) :=
      _root_.Nat.rec (fun _ => identity 0)
        (fun n preceding atPosition =>
          tensor (preceding (fun i => atPosition i.castSucc)) (atPosition (_root_.Fin.last n)))
    let bubbleMorphism (b : Bubble) : H (0, 0) :=
      stack (stack cup (tensor (identity 1) (tokenWithDots b.1))) cap
    let bubbleRow (bubbles : _root_.List Bubble) : H (0, 0) :=
      bubbles.foldr (fun b rest => tensor (bubbleMorphism b) rest) (identity 0)
    let m := d.1
    let marks := d.2.1
    -- Definition 4.3 permits a fixed order for each bubble chain.
    -- Multiset.toList chooses one list per permutation class, retaining multiplicities.
    let bubbles : _root_.List Bubble :=
      _root_.Multiset.toList (d.2.2.1 : _root_.Multiset Bubble)
    let middle := d.2.2.2.1
    let halves := d.2.2.2.2
    let lowerMarks : H (r, r) := row r (fun i =>
      let j := _root_.Fin.castAdd s i
      let partner := m.1 j
      if r ≤ partner.val ∨ partner < j then tokenWithDots (marks (component m j))
      else identity 1)
    let upperMarks : H (s, s) := row s (fun i =>
      let j := _root_.Fin.natAdd r i
      let partner := m.1 j
      if r ≤ partner.val ∧ j < partner then tokenWithDots (marks (component m j))
      else identity 1)
    let lowerWord : H (r, middle.length) :=
      shift (by simp [bottom]) rfl (drawWord middle halves.1.1 (bottom m) halves.2.2.1)
    let upperWord : H (middle.length, s) :=
      shift rfl (by simp [top]) (drawWord (top m) halves.1.2 middle halves.2.2.2.1)
    stack (stack (stack (stack lowerMarks lowerWord)
      (tensor (identity middle.length) (bubbleRow bubbles))) upperWord) upperMarks
  let P := _root_.AffineFrobeniusBrauerPresentation K A F
  let typeOf {T : Type _} (_ : T) : Type _ := T
  let Hom (b : _root_.Nat × _root_.Nat) := typeOf (P.1 (.inr (.inl (.inl b))) (fun i => _root_.Fin.elim0 i))
  let identity (n : _root_.Nat) : Hom (n, n) := P.1 (.inl (.inl n)) (fun i => _root_.Fin.elim0 i)
  let cup : Hom (0, 2) := P.1 (.inl (.inr (.inl 0))) (fun i => _root_.Fin.elim0 i)
  let cap : Hom (2, 0) := P.1 (.inl (.inr (.inl 1))) (fun i => _root_.Fin.elim0 i)
  let cross : Hom (2, 2) := P.1 (.inl (.inr (.inl 2))) (fun i => _root_.Fin.elim0 i)
  let dot : Hom (1, 1) := P.1 (.inl (.inr (.inl 3))) (fun i => _root_.Fin.elim0 i)
  let token (a : A) : Hom (1, 1) := P.1 (.inl (.inr (.inr a))) (fun i => _root_.Fin.elim0 i)
  let stack {a b c : _root_.Nat} (lower : Hom (a, b)) (upper : Hom (b, c)) : Hom (a, c) :=
    P.1 (.inr (.inr (.inl (a, b, c))))
      (fun i => _root_.Fin.cases lower (fun j => _root_.Fin.cases upper (fun k => _root_.Fin.elim0 k) j) i)
  let tensor {a b c d : _root_.Nat} (left : Hom (a, b)) (right : Hom (c, d)) : Hom (a + c, b + d) :=
    P.1 (.inr (.inr (.inr ((a, b), (c, d)))))
      (fun i => _root_.Fin.cases left (fun j => _root_.Fin.cases right (fun k => _root_.Fin.elim0 k) j) i)
  let evaluate (representative : ∀ m : Matching, Representative m) :
      Diagram representative → Hom (r, s) :=
    renderIn (H := Hom) identity cup cap cross dot token (@stack) (@tensor) representative
  Σ representative : (∀ m : Matching, Representative m),
    Σ render : Diagram representative → Hom (r, s),
      {D : _root_.Set (Hom (r, s)) //
        (∀ d : Diagram representative, render d = evaluate representative d) ∧
        (∀ f : Hom (r, s), f ∈ D ↔ ∃ d : Diagram representative, render d = f) ∧
        (∀ (m : Matching) (marks : StringOf m → Mark) (bubbles : _root_.List Bubble),
          render ⟨m, atBand m (representative m) marks bubbles⟩ ∈ D)}) :=
(fun K A _ _ _ F JPlus JMinus => by
  intro Eigenspace BPlus BMinus plusHomogeneous minusHomogeneous r s
  intro Endpoint Matching StringOf component bottom top Move Tile inputWires outputWires
  intro beforeTile afterTile connects bendOn crossingOf allowedTile NormalWord
  intro Label labelValue Mark Bubble isCup isCap InBand Representative Decorations atBand Diagram renderIn
  intro P typeOf Hom identity cup cap cross dot token stack tensor evaluate
  let representative (m : Matching) : Representative m :=
    _root_.Classical.choice (by
      obtain ⟨middle, lower, upper, certified⟩ :=
        (show ∃ (middle : _root_.List Endpoint) (lower upper : _root_.List Tile),
        connects (bottom m) middle lower ∧ connects middle (top m) upper ∧
        NormalWord m (lower ++ upper) ∧ InBand lower upper from
          _root_.decoratedBrauerMatchingSet_existsBand r s m)
      exact ⟨⟨middle, ⟨(lower, upper), certified⟩⟩⟩)
  exact ⟨representative, evaluate representative, _root_.Set.range (evaluate representative), ⟨
    (show ∀ d : Diagram representative, evaluate representative d = evaluate representative d
      from fun _ => rfl),
    (show ∀ f : Hom (r, s), f ∈ _root_.Set.range (evaluate representative) ↔
      ∃ d : Diagram representative, evaluate representative d = f from fun _ => _root_.Iff.rfl),
    (show ∀ (m : Matching) (marks : StringOf m → Mark) (bubbles : _root_.List Bubble),
      evaluate representative ⟨m, atBand m (representative m) marks bubbles⟩ ∈
        _root_.Set.range (evaluate representative)
      from fun m marks bubbles => ⟨⟨m, atBand m (representative m) marks bubbles⟩, rfl⟩)⟩⟩)

#print axioms decoratedBrauerMatchingSet_existsBand
#print axioms DecoratedBrauerMatchingSet
#print axioms decoratedBrauerMatchingSet_oneWire

theorem checkOneWireProjection : (
∀ (K : Type*) (A : Type*) [_root_.Field K] [_root_.Ring A] [_root_.Algebra K A]
  (F : _root_.SymmetricInvolutiveFrobeniusData K A) (JPlus JMinus : Type*),
  let Eigenspace (eigenvalue : K) : _root_.Submodule K A :=
    _root_.Module.End.eigenspace F.2.2.1 eigenvalue
  ∀ (BPlus : _root_.Module.Basis JPlus K (Eigenspace 1))
    (BMinus : _root_.Module.Basis JMinus K (Eigenspace (-1)))
    (plusHomogeneous : ∀ i : JPlus, ∃ p : _root_.ZMod 2, (BPlus i : A) ∈ F.1 p)
    (minusHomogeneous : ∀ i : JMinus, ∃ p : _root_.ZMod 2, (BMinus i : A) ∈ F.1 p),
  let P := _root_.AffineFrobeniusBrauerPresentation K A F
  let typeOf {T : Type _} (_ : T) : Type _ := T
  let Hom (b : _root_.Nat × _root_.Nat) := typeOf (P.1 (.inr (.inl (.inl b))) (fun i => _root_.Fin.elim0 i))
  let identity (n : _root_.Nat) : Hom (n, n) := P.1 (.inl (.inl n)) (fun i => _root_.Fin.elim0 i)
  let cup : Hom (0, 2) := P.1 (.inl (.inr (.inl 0))) (fun i => _root_.Fin.elim0 i)
  let cap : Hom (2, 0) := P.1 (.inl (.inr (.inl 1))) (fun i => _root_.Fin.elim0 i)
  let cross : Hom (2, 2) := P.1 (.inl (.inr (.inl 2))) (fun i => _root_.Fin.elim0 i)
  let dot : Hom (1, 1) := P.1 (.inl (.inr (.inl 3))) (fun i => _root_.Fin.elim0 i)
  let token (a : A) : Hom (1, 1) := P.1 (.inl (.inr (.inr a))) (fun i => _root_.Fin.elim0 i)
  let stack {a b c : _root_.Nat} (lower : Hom (a, b)) (upper : Hom (b, c)) : Hom (a, c) :=
    P.1 (.inr (.inr (.inl (a, b, c))))
      (fun i => _root_.Fin.cases lower (fun j => _root_.Fin.cases upper (fun k => _root_.Fin.elim0 k) j) i)
  let tensor {a b c d : _root_.Nat} (left : Hom (a, b)) (right : Hom (c, d)) : Hom (a + c, b + d) :=
    P.1 (.inr (.inr (.inr ((a, b), (c, d)))))
      (fun i => _root_.Fin.cases left (fun j => _root_.Fin.cases right (fun k => _root_.Fin.elim0 k) j) i)

  let D := DecoratedBrauerMatchingSet K A F JPlus JMinus BPlus BMinus plusHomogeneous minusHomogeneous 1 1
  ∀ (stackId : ∀ f : Hom (1,1), stack f (identity 1) = f)
    (idTensor : ∀ f : Hom (1,1), tensor (identity 0) f = f)
    (tensorId : ∀ b : Hom (0,0), tensor b (identity 0) = b)
    (iOpen iBubble : JPlus),
    let b := stack (stack cup (tensor (identity 1) (token (BPlus iBubble)))) cap
    stack (token (BPlus iOpen)) (tensor (identity 1) b) ∈ D.2.2.1
) := by
  intro K A _ _ _ F JPlus JMinus Eigenspace BPlus BMinus plusHomogeneous minusHomogeneous
  intro P typeOf Hom identity cup cap cross dot token stack tensor D
  intro stackId idTensor tensorId iOpen iBubble b
  exact decoratedBrauerMatchingSet_oneWire K A F JPlus JMinus BPlus BMinus
    plusHomogeneous minusHomogeneous (H := Hom) identity cup cap cross dot token (@stack) (@tensor)
    D.1 D.2.1 D.2.2.1 D.2.2.2.1 D.2.2.2.2.2 stackId idTensor tensorId iOpen iBubble

#print axioms checkOneWireProjection
