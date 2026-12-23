module

public import Hstar.EGraph.Atlas
public import Mathlib.Data.Finset.Prod

/-!
# Storage certificates for finite application tables

A workload lists the child pairs of the applications to retain. Count each key
once, regardless of the number of source spellings or the result class.
Nullary names cost one entry each, even when two names have the same meaning.
-/

@[expose] public section
namespace Hstar.EGraph.Compression


variable {X Y Z : Type}

/-- A coarser key cannot increase the number of entries. -/
theorem image_le [DecidableEq Y] [DecidableEq Z] (s : Finset X) (f : X → Y) (g : X → Z)
    (h : ∀ a ∈ s, ∀ b ∈ s, f a = f b → g a = g b) :
    (s.image g).card ≤ (s.image f).card := by
  classical
  let pairs := s.image fun x => (f x, g x)
  have hi : Set.InjOn Prod.fst (pairs : Set (Y × Z)) := by
    intro p hp q hq he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    exact Prod.ext he (h a ha b hb he)
  have hc : (pairs.image Prod.snd).card ≤ (pairs.image Prod.fst).card := by
    rw [Finset.card_image_of_injOn hi]
    exact Finset.card_image_le
  simpa only [pairs, Finset.image_image, Function.comp_def] using hc

/-- Stored nodes for a fixed vocabulary of size n and application workload w. -/
def nodes [DecidableEq Y] (n : Nat) (w : Finset (Term × Term)) (key : Term → Y) : Nat :=
  n + (w.image (Prod.map key key)).card

variable {n : Nat} {w : Finset (Term × Term)} {u : Finset Term}

/-- Only applications of represented children are charged. -/
def Covered (w : Finset (Term × Term)) (u : Finset Term) : Prop := w ⊆ u ×ˢ u

theorem nodes_le [DecidableEq Y] [DecidableEq Z] (hw : Covered w u)
    (f : Term → Y) (g : Term → Z)
    (h : ∀ a ∈ u, ∀ b ∈ u, f a = f b → g a = g b) :
    nodes n w g ≤ nodes n w f := by
  apply Nat.add_le_add_left
  apply image_le
  intro a ha b hb he
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp (hw ha)
  obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp (hw hb)
  exact Prod.ext (h _ ha₁ _ hb₁ (congrArg Prod.fst he))
    (h _ ha₂ _ hb₂ (congrArg Prod.snd he))

theorem nodes_dense [DecidableEq Y] (n : Nat) (u : Finset Term) (key : Term → Y) :
    nodes n (u ×ˢ u) key = n + (u.image key).card ^ 2 := by
  have he : (u ×ˢ u).image (Prod.map key key) = u.image key ×ˢ u.image key := by
    ext ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists, Prod.map_apply,
      Prod.mk.injEq]
    grind
  rw [nodes, he, Finset.card_product, sq]

theorem nodes_bound [DecidableEq Y] (hw : Covered w u) (key : Term → Y) :
    nodes n w key ≤ n + (u.image key).card ^ 2 := by
  rw [← nodes_dense]
  exact Nat.add_le_add_left (Finset.card_le_card (Finset.image_mono _ hw)) _

open scoped Classical in
/-- Exact storage for the same workload after all contextual equalities. -/
noncomputable def optimal (n : Nat) (w : Finset (Term × Term)) : Nat :=
  nodes n w denoteTerm

/-- A finite observation label must agree on equal behaviors.
It can conflate distinct behaviors, giving a conservative lower bound. -/
theorem sandwich [DecidableEq Y] [DecidableEq Z] (hw : Covered w u)
    (key : Term → Y) (label : Term → Z)
    (sound : ∀ a ∈ u, ∀ b ∈ u, key a = key b → denoteTerm a = denoteTerm b)
    (obs : ∀ a ∈ u, ∀ b ∈ u, denoteTerm a = denoteTerm b → label a = label b) :
    nodes n w label ≤ optimal n w ∧ optimal n w ≤ nodes n w key := by
  classical
  exact ⟨nodes_le hw _ _ obs, nodes_le hw _ _ sound⟩

/-- A check using just the two finite tables, including the empty workload. -/
theorem ten_percent [DecidableEq Y] [DecidableEq Z] (hw : Covered w u)
    (key : Term → Y) (label : Term → Z)
    (sound : ∀ a ∈ u, ∀ b ∈ u, key a = key b → denoteTerm a = denoteTerm b)
    (obs : ∀ a ∈ u, ∀ b ∈ u, denoteTerm a = denoteTerm b → label a = label b)
    (check : 10 * nodes n w key ≤ 11 * nodes n w label) :
    optimal n w ≤ nodes n w key ∧ 10 * nodes n w key ≤ 11 * optimal n w := by
  obtain ⟨lo, hi⟩ := sandwich (n := n) hw key label sound obs
  exact ⟨hi, check.trans (Nat.mul_le_mul_left _ lo)⟩

/-- One certified failed comparison in either direction distinguishes two children. -/
def Apart (A : Atlas) (x y : Term) : Prop := (x, y) ∈ A.neg ∨ (y, x) ∈ A.neg

theorem Apart.ne {A : Atlas} {x y : Term} (h : Apart A x y) :
    denoteTerm x ≠ denoteTerm y := by
  intro he
  rcases h with h | h
  · exact A.neg_sound _ h he.le
  · exact A.neg_sound _ h he.ge

/-- A sample of pairwise separated application keys certifies a storage lower bound.
The application results themselves can all be equal. -/
theorem separated_bound (A : Atlas) (s : Finset (Term × Term)) (hs : s ⊆ w)
    (sep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Apart A a.1 b.1 ∨ Apart A a.2 b.2) :
    n + s.card ≤ optimal n w := by
  classical
  have hi : Set.InjOn (Prod.map denoteTerm denoteTerm) (s : Set (Term × Term)) := by
    intro a ha b hb he
    by_contra hn
    rcases sep a ha b hb hn with h | h
    · exact h.ne (congrArg Prod.fst he)
    · exact h.ne (congrArg Prod.snd he)
  unfold optimal nodes
  rw [← Finset.card_image_of_injOn hi]
  exact Nat.add_le_add_left (Finset.card_le_card (Finset.image_mono _ hs)) _

end Hstar.EGraph.Compression
