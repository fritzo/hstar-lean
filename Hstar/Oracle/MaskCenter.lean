module

public import Hstar.Oracle.MaskInterval
import Hstar.Oracle.SamplingNucleus
import Hstar.Oracle.MaskMeet
import Hstar.Oracle.CompletedOrder

/-! # The Boolean center is the full powerset
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace MaskStream
open DataTerms

open Samples.Deflation
local notation "U" => name Set.univ

def Complements (p q : Completion) := p ⊔ q = U ∧ comp p q = floor

variable {s t : Set ℕ} {p q : Completion}

theorem complement (s : Set ℕ) : Complements (region s) (region sᶜ) := by
  rw [Complements,region_join,region_meet,Set.union_compl_self,Set.inter_compl_self,
    region_all,region_empty]
  exact ⟨rfl,rfl⟩

namespace Complements

variable (u : Complements p q)
include u

theorem below : p ≤ U := le_sup_left.trans_eq u.1
theorem other : q ≤ U := le_sup_right.trans_eq u.1
theorem lower : floor ≤ p := u.2.ge.trans (product_le (u.other.trans (name_le _)))
theorem swap : Complements q p :=
  ⟨(sup_comm q p).trans u.1,
    (commute_comp (u.other.trans (name_le _)) (u.below.trans (name_le _))).trans u.2⟩

theorem split : seen q = (seen p)ᶜ := by
  have j := (seen_join p q).symm.trans ((congrArg seen u.1).trans seen_all)
  have k := (seen_meet (u.below.trans (name_le _)) (u.other.trans (name_le _))).symm.trans
    ((congrArg seen u.2).trans seen_floor)
  ext i
  constructor
  · intro a b
    have m : i ∈ seen p ∩ seen q := ⟨b,a⟩
    rw [k] at m
    exact m
  intro a
  have m : i ∈ seen p ∪ seen q := j.symm ▸ Set.mem_univ i
  exact m.resolve_left a

theorem exact : p = region (seen p) := by
  apply le_antisymm ((region_iff u.below).mpr (Set.Subset.refl _))
  have e : region (seen p) = comp (p ⊔ q) (region (seen p)) := by
    rw [u.1]
    exact le_antisymm ((meet (name_le _) (region_le _)).mpr ⟨region_top _,le_rfl⟩)
      (product_le_right (name_le _))
  rw [e,comp_join]
  apply sup_le (product_le (region_le _))
  have a : q ≤ region (seen p)ᶜ := u.split ▸ (region_iff u.other).mpr (Set.Subset.refl _)
  exact (comp_mono a le_rfl).trans ((complement (seen p)).swap.2.le.trans u.lower)

end Complements

theorem center : Complements p q ↔ ∃! s, p = region s ∧ q = region sᶜ := by
  constructor
  · intro u
    exact ⟨seen p,⟨u.exact,u.swap.exact.trans (congrArg region u.split)⟩,
      fun _ h => region_injective (h.1.symm.trans u.exact)⟩
  rintro ⟨s,⟨rfl,rfl⟩,_⟩
  exact complement s

theorem complemented : (∃ q, Complements p q) ↔ ∃ s, p = region s :=
  ⟨by rintro ⟨q,d⟩; exact ⟨_,d.exact⟩,
   by rintro ⟨s,rfl⟩; exact ⟨_,complement s⟩⟩

theorem atom_mem (s : Set ℕ) (n : ℕ) : atom n ≤ region s ↔ n ∈ s := by
  refine ⟨fun h => by_contra fun e =>
    (misses n n).mp (h.trans ((region_gap s n).mpr e)) rfl,
    fun h => ((member n).mpr h).trans le_sup_right⟩

theorem singleton_region (i : ℕ) : region {i} = floor ⊔ atom i := by
  rw [region,singleton]

end MaskStream

end Hstar.Observation.Completion
