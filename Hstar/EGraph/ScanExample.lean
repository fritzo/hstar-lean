module

public import Hstar.EGraph.Budget
public import Hstar.EGraph.StorageExample
import Hstar.EGraph.MinimalRules

/-!
# Exact price and work threshold for a full application table
-/

@[expose] public section
namespace Hstar.EGraph.Horn.Example

open Compression

def problem (price : Rule → Nat) : Problem where
  names := 3
  terms := children
  workload := full
  covered := Finset.Subset.refl _
  library := base ∪ etaRules
  price := price

private theorem core_work : scan children etaRules = 108 := by decide +kernel

private theorem first : nodes 3 full (checkpoint children etaRules 1) = 7 := by decide +kernel

private theorem initial (s : Library) : nodes 3 full (checkpoint children s 0) = 12 := by
  change nodes 3 full (key children ∅) = 12
  decide +kernel

theorem price_work (price : Rule → Nat) (bits work : Nat) :
    10 * (problem price).best bits work ≤ 11 * optimal 3 full ↔
      Horn.cost price etaRules ≤ bits ∧ 108 ≤ work := by
  refine ((problem price).reaches bits work).trans ?_
  constructor
  · rintro ⟨s, hs, hc, t, ht, h⟩
    have ok : Fits 3 children full s :=
      (Nat.mul_le_mul_left 10 (checkpoint_bound 3 (problem price).covered s t)).trans h
    have inc := (full_core hs).mp ok
    refine ⟨(cost_mono price inc).trans hc, ?_⟩
    have hpos : 1 ≤ t := by
      cases t with
      | zero =>
        change 10 * nodes 3 full (checkpoint children s 0) ≤ 11 * optimal 3 full at h
        rw [initial, full_optimal] at h
        omega
      | succ => omega
    have hs' : theory etaRules ⊆ theory s :=
      Finset.insert_subset_insert _ (Finset.insert_subset_insert _ inc)
    rw [← core_work, ← one_mul (scan children etaRules)]
    exact (Nat.mul_le_mul hpos (Nat.mul_le_mul_right _ (Finset.card_le_card hs'))).trans ht
  · rintro ⟨hc, ht⟩
    refine ⟨etaRules, Finset.subset_union_right, hc, 1, ?_, ?_⟩
    · change 1 * scan children etaRules ≤ work
      rwa [one_mul, core_work]
    · change 10 * nodes 3 full (checkpoint children etaRules 1) ≤ 11 * optimal 3 full
      rw [first, full_optimal]
      decide

theorem larger_slower :
    nodes 3 full (served children etaRules 108) <
      nodes 3 full (served children (base ∪ etaRules) 108) := by
  have he : rounds children etaRules 108 = 1 := by decide +kernel
  have hb : rounds children (base ∪ etaRules) 108 = 0 := by decide +kernel
  unfold served
  rw [he, hb, first, initial]
  decide

end Hstar.EGraph.Horn.Example
