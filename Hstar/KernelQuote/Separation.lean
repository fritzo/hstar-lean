module

public import Hstar.Oracle.SpineOrder
public import Hstar.KernelQuote.Codec
public import Hstar.KernelQuote.Probe

/-! # Different kernel quotes force both negative comparisons in the Horn calculus -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation.Completion
open Reflection.Work
open Development
variable {α : Type} (c : Codec α) {x y : α} {s : Bundle}

theorem Apart.negative {a b : Term} (h : Apart a b) (i : Spine.rules ⊆ s) :
    Proves s (.nle a b) := by
  obtain ⟨p,j,k⟩ := h .top .bottom
  exact Spine.apart i p j k

theorem negative (i : Spine.rules ⊆ s) (h : x ≠ y) :
    Proves s (.nle (c.term x) (c.term y)) := by
  apply Apart.negative _ i
  exact fun a b => ⟨_,separate (show c.put x ≠ c.put y from fun e => h (c.injective e)) a b⟩

theorem order_iff (x y : α) :
    DataTerms.value (c.term x) ≤ DataTerms.value (c.term y) ↔ x = y := by
  constructor
  · intro h
    by_contra k
    exact (negative c (s := Spine.rules) (fun _ j => j) k).sound Spine.certified h
  rintro rfl
  exact le_rfl

theorem signed_iff (i : Spine.rules ⊆ s) (j : Certified s) (x y : α) :
    Proves s (.nle (c.term x) (c.term y)) ↔ x ≠ y := by
  exact ⟨fun h e => h.sound j ((order_iff c x y).mpr e), negative c i⟩

theorem congruent {a b : Term} (e : Proves s (.eq a b)) (p : List Term) :
    Proves s (.eq (spine a p) (spine b p)) := by
  induction p generalizing a b with
  | nil => exact e
  | cons _ _ ih => exact ih (.ap e (.refl _))

theorem Apart.collapse {x y : Term} (d : Apart x y) (i : Spine.rules ⊆ s)
    (e : Proves s (.eq x y)) (a b : Term) : Proves s (.eq a b) := by
  obtain ⟨r,p,q⟩ := d a b
  exact .trans (.symm (Spine.reduce i p)) (.trans (congruent e r) (Spine.reduce i q))

/-- This conclusion uses derivability alone, without a model assumption. -/
theorem collapse (i : Spine.rules ⊆ s) (h : x ≠ y) (e : Proves s (.eq (c.term x) (c.term y)))
    (a b : Term) : Proves s (.eq a b) := by
  apply Apart.collapse _ i e a b
  exact fun u v => ⟨_,separate (show c.put x ≠ c.put y from fun r => h (c.injective r)) u v⟩

def Nontrivial (s : Bundle) := ¬ ∀ a b, Proves s (.eq a b)

theorem equality_iff (i : Spine.rules ⊆ s) (j : Nontrivial s) (x y : α) :
    Proves s (.eq (c.term x) (c.term y)) ↔ x = y := by
  constructor
  · intro e
    by_contra h
    exact j (collapse c i h e)
  rintro rfl
  exact .refl _

end Hstar.KernelQuote
