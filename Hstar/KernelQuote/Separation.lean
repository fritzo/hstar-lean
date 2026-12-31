module

public import Hstar.Oracle.SpineOrder
public import Hstar.KernelQuote.Codec
import Hstar.KernelQuote.Probe

/-! # Different kernel quotes force both negative comparisons in the Horn calculus -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation.Completion
open Reflection.Work
open Development
variable {α : Type} (c : Codec α) {x y : α} {s : Bundle}

theorem negative (i : Spine.rules ⊆ s) (h : x ≠ y) :
    Proves s (.nle (c.term x) (c.term y)) := by
  obtain ⟨p,q⟩ := separate (show c.put x ≠ c.put y from fun e => h (c.injective e)) .top .bottom
  exact Spine.apart i _ p q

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

/-- This conclusion uses derivability alone, without a model assumption. -/
theorem collapse (i : Spine.rules ⊆ s) (h : x ≠ y) (e : Proves s (.eq (c.term x) (c.term y)))
    (a b : Term) : Proves s (.eq a b) := by
  obtain ⟨p,q⟩ := separate (show c.put x ≠ c.put y from fun e => h (c.injective e)) a b
  exact .trans (.symm (Spine.reduce i p)) (.trans (congruent e _) (Spine.reduce i q))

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
