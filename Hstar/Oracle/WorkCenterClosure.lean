module

public import Hstar.Oracle.WorkCenterRead
public import Hstar.Oracle.MaskCenter
import Hstar.Oracle.MaskMeet
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.UniqueFix

/-! # A closure equation characterizes the complemented programs without a witness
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
def hull := Term.closure ▹ canonicalize

theorem full (d : p ≤ I) : app v(hull) p = p ⊔ app F p := by
  rw [hull,value_app,show v(Term.closure) = V from rfl]
  refine le_antisymm (closure_le le_sup_left ?_)
    (sup_le (le_closure _ _) ((app_mono le_rfl (le_closure _ _)).trans (map_closure_le _ _)))
  have e : app F p ≤ I := (exact d).le.trans (region_le _)
  rw [exact (sup_le d e),seen_join,exact d,seen_region,Set.union_self]
  exact le_sup_right

theorem restricted (d : p ≤ U) : app v(hull) p = region (seen p) := by
  have e := d.trans (name_le _)
  rw [full e,exact e,sup_eq_right.mpr ((region_iff d).mpr (Set.Subset.refl _))]

theorem fixes (s : Set ℕ) : app v(hull) (region s) = region s := by
  rw [restricted (region_top s),seen_region]

theorem recognizes : (p ≤ U ∧ app v(hull) p = p) ↔ ∃ q, Complements p q := by
  rw [complemented]
  constructor
  · rintro ⟨d,e⟩
    exact ⟨_,e.symm.trans (restricted d)⟩
  rintro ⟨s,rfl⟩
  exact ⟨region_top s,fixes s⟩

theorem intro_iff : (p ≤ I ∧ app F p = p) ↔ ∃ q, Complements p q := by
  rw [complemented]
  constructor
  · rintro ⟨d,h⟩
    exact ⟨_,h.symm.trans (exact d)⟩
  rintro ⟨s,rfl⟩
  exact ⟨region_le _,by rw [exact (region_le _),seen_region]⟩

theorem short : (p ≤ U ∧ app F p ≤ p) ↔ ∃ q, Complements p q := by
  rw [← recognizes]
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d,(full (d.trans (name_le _))).trans (sup_eq_left.mpr h)⟩
  rintro ⟨d,e⟩
  exact ⟨d,sup_eq_left.mp ((full (d.trans (name_le _))).symm.trans e)⟩

theorem preserves_join (d : p ≤ I) (e : q ≤ I) :
    app F (p ⊔ q) = app F p ⊔ app F q := by
  rw [exact (sup_le d e),seen_join,exact d,exact e,region_join]

theorem preserves_meet (d : p ≤ I) (e : q ≤ I) :
    app F (comp p q) = comp (app F p) (app F q) := by
  rw [exact (prod_le_id d e),seen_meet d e,exact d,exact e,region_meet]

theorem floor_at : app F bot = floor := by
  have k : seen bot = ∅ := Set.eq_empty_of_forall_notMem fun _ h => h (embed_bot_le _)
  rw [exact (embed_bot_le _),k,region_empty]

theorem all_at : app F I = U := by
  have k : seen I = Set.univ := Set.Subset.antisymm (Set.subset_univ _) (by
    rw [← seen_all]; exact seen_mono (name_le _))
  rw [exact le_rfl,k,region_all]

theorem least : app Y F = floor := by
  have k : app F floor = floor := by
    rw [exact (floor_top.trans (name_le _)),seen_floor,region_empty]
  exact le_antisymm (Y_le k.le) (floor_at.ge.trans
    ((app_mono le_rfl (embed_bot_le _)).trans_eq (UniqueFix.unfold _).symm))

end Center

end Hstar.Observation.Completion.Reflection.Work
