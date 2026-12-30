module

import Hstar.Oracle.MaskMeet
import Hstar.Oracle.SamplingNucleus
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.MaskCenter
public import Hstar.Oracle.WorkCenterRead
import Hstar.Oracle.WorkCenterClosure

/-! # Comparison and complementation without normalized inputs
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Center
open DataTerms (value value_app value_comp)
open MaskStream Samples.Deflation
local notation "v(" x ")" => value x
local notation "V" => Completion.embed (Algebra.denote Term.closure)
local notation "I" => Completion.embed (Algebra.denote Term.identity)
local notation "Y" => Completion.embed (Algebra.denote Term.leastFixedPoint)
local notation "bot" => Completion.embed (⊥ : Behavior)
local notation "U" => name Set.univ
local infixr:60 " ◆ " => Term.comp
local infixl:70 " ▹ " => Term.app
variable {p q : Completion}
local notation "F" => value canonicalize

theorem range (d : p ≤ I) : app F p ≤ U ∧ app F (app F p) = app F p := by
  rw [exact d]
  exact ⟨region_top _,by rw [exact (region_le _),seen_region]⟩

theorem inside (d : p ≤ U) : p ≤ app F p := by
  rw [exact (d.trans (name_le _))]
  exact (region_iff d).mpr (Set.Subset.refl _)

theorem compare (d : p ≤ U) (k : app F q = q) : app F p ≤ q ↔ p ≤ q :=
  ⟨fun h => (inside d).trans h,fun h => (app_mono le_rfl h).trans_eq k⟩

theorem forget (d : p ≤ I) : app F (comp p U) = app F p := by
  rw [preserves_meet d (name_le _),exact (name_le _),seen_all,region_all]
  exact le_antisymm (product_le (name_le _))
    ((meet ((range d).1.trans (name_le _)) (name_le _)).mpr ⟨le_rfl,(range d).1⟩)

theorem detection (d : p ≤ I) (n : ℕ) : atom n ≤ app F p ↔ ¬ p ≤ gap n := by
  rw [exact d,atom_mem]
  exact Iff.rfl

theorem relax (h : p ⊔ q = U) (k : comp p q ≤ floor) :
    Complements (floor ⊔ p) (floor ⊔ q) := by
  have d := (le_sup_left.trans_eq h).trans (name_le _)
  have e := (le_sup_right.trans_eq h).trans (name_le _)
  have a := floor_top.trans (name_le _)
  constructor
  · rw [sup_sup_sup_comm,sup_idem,h,sup_eq_right.mpr floor_top]
  apply le_antisymm
  · rw [comp_join,commute_comp d (sup_le a e),comp_join,commute_comp e d]
    exact sup_le (product_le (sup_le a e)) (sup_le (product_le d) k)
  exact (meet (sup_le a d) (sup_le a e)).mpr ⟨le_sup_left,le_sup_left⟩

theorem force (h : p ⊔ q = U) (k : comp p q ≤ floor) :
    app F p = floor ⊔ p := by
  have d := (le_sup_left.trans_eq h).trans (name_le _)
  rw [exact d]
  have i := (relax h k).exact
  rw [seen_join,seen_floor,Set.empty_union] at i
  exact i.symm

theorem disjoint (d : p ≤ U) (e : q ≤ U) :
    comp p q ≤ floor ↔ comp (app F p) (app F q) = floor := by
  rw [← preserves_meet (d.trans (name_le _)) (e.trans (name_le _))]
  have t : comp p q ≤ U := (product_le (e.trans (name_le _))).trans d
  have k : app F floor = floor := by
    rw [exact (floor_top.trans (name_le _)),seen_floor,region_empty]
  exact ⟨fun h => le_antisymm ((compare t k).mpr h)
    (floor_at.ge.trans (app_mono le_rfl (embed_bot_le _))),fun h => (compare t k).mp h.le⟩

end Center

end Hstar.Observation.Completion.Reflection.Work
