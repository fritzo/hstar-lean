module

public import Hstar.Oracle.MaskResidual
import Hstar.Oracle.SamplingNucleus
import Hstar.Oracle.MaskMeet
import Hstar.Oracle.CompletedOrder

/-! # The greatest program missing a prescribed family of coordinates
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "I" => embed (Algebra.denote Term.identity)
namespace MaskStream
open DataTerms

open Samples.Deflation
def floor := ⨆ i, comp (atom i) (gap i)
def region (s : Set ℕ) := floor ⊔ name s
def seen (p : Completion) : Set ℕ := {n | ¬ p ≤ gap n}

local notation "U" => name Set.univ

variable {s t : Set ℕ} {p q : Completion}

theorem atom_top (n : ℕ) : atom n ≤ U := (member n).mpr (Set.mem_univ n)

theorem floor_top : floor ≤ U :=
  iSup_le fun i => (product_le (gap_prime i).1).trans (atom_top i)

theorem region_top (s : Set ℕ) : region s ≤ U :=
  sup_le floor_top (name_order.mpr (Set.subset_univ _))

theorem region_le (s : Set ℕ) : region s ≤ I := (region_top s).trans (name_le _)

theorem floor_gap (n : ℕ) : floor ≤ gap n := by
  apply iSup_le
  intro i
  by_cases h : i = n
  · subst i
    exact product_le_right (atom_le n)
  exact (product_le (gap_prime i).1).trans ((misses i n).mpr h)

theorem region_gap (s : Set ℕ) (n : ℕ) : region s ≤ gap n ↔ n ∉ s := by
  rw [region,sup_le_iff,gap_name,and_iff_right (floor_gap n)]

theorem seen_region (s : Set ℕ) : seen (region s) = s := by
  ext n
  exact (not_congr (region_gap s n)).trans not_not

theorem seen_mono (d : p ≤ q) : seen p ⊆ seen q :=
  fun _ h k => h (d.trans k)

theorem region_order : region s ≤ region t ↔ s ⊆ t :=
  ⟨fun h => by simpa only [seen_region] using seen_mono h,
    fun h => sup_le_sup le_rfl (name_order.mpr h)⟩

theorem region_injective : Function.Injective region :=
  Function.LeftInverse.injective (g := seen) seen_region

theorem seen_meet (d : p ≤ I) (e : q ≤ I) :
    seen (comp p q) = seen p ∩ seen q := by
  ext n
  exact ⟨fun h => ⟨seen_mono (product_le e) h,seen_mono (product_le_right d) h⟩,
    fun h v => ((gap_prime n).2 d e v).elim h.1 h.2⟩

theorem seen_join (p q : Completion) : seen (p ⊔ q) = seen p ∪ seen q := by
  ext n
  change ¬ p ⊔ q ≤ gap n ↔ (¬ p ≤ gap n) ∨ (¬ q ≤ gap n)
  rw [sup_le_iff,not_and_or]

theorem seen_floor : seen floor = ∅ := Set.eq_empty_of_forall_notMem fun i h => h (floor_gap i)

theorem seen_all : seen U = Set.univ := by
  simpa only [region,sup_eq_right.mpr floor_top] using seen_region Set.univ

theorem fragments (d : p ≤ U) :
    p = ⨆ i : (Set.univ : Set ℕ), comp (atom i.val) p := by
  rw [← comp_all,← by_coordinates]
  exact le_antisymm ((meet (name_le _) (d.trans (name_le _))).mpr ⟨d,le_rfl⟩)
    (product_le_right (name_le _))

/-- The coordinate support is left adjoint to region on the interval. -/
theorem region_iff (d : p ≤ U) : p ≤ region s ↔ seen p ⊆ s := by
  refine ⟨fun h => (seen_mono h).trans (seen_region s).subset,fun h => ?_⟩
  conv_lhs => rw [fragments d]
  apply iSup_le
  intro i
  by_cases u : p ≤ gap i.val
  · exact le_trans (comp_mono le_rfl u) (le_trans
      (le_iSup (fun i => comp (atom i) (gap i)) i.val) le_sup_left)
  exact ((product_le (d.trans (name_le _))).trans ((member i.val).mpr (h u))).trans le_sup_right

theorem region_all : region Set.univ = U := sup_eq_right.mpr floor_top

theorem region_empty : region ∅ = floor := by
  apply le_antisymm _ le_sup_left
  change region ∅ ≤ floor
  rw [fragments (region_top ∅)]
  apply iSup_le
  intro i
  exact (comp_mono le_rfl ((region_gap ∅ i.val).mpr (Set.notMem_empty _))).trans
    (le_iSup (fun j => comp (atom j) (gap j)) i.val)

theorem region_meet (s t : Set ℕ) : comp (region s) (region t) = region (s ∩ t) := by
  apply le_antisymm
  · rw [region_iff ((product_le (region_le t)).trans (region_top s)),
      seen_meet (region_le s) (region_le t),seen_region,seen_region]
  exact (meet (region_le s) (region_le t)).mpr
    ⟨region_order.mpr Set.inter_subset_left,region_order.mpr Set.inter_subset_right⟩

theorem region_join (s t : Set ℕ) : region s ⊔ region t = region (s ∪ t) := by
  simp only [region,name_join]
  rw [sup_sup_sup_comm,sup_idem]

end MaskStream

end Hstar.Observation.Completion
