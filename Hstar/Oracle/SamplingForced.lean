module

public import Hstar.Oracle.SamplingSubstitution
public import Hstar.Oracle.InvariantData
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Which evaluations follow from all comparisons on a carrier?
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Samples
open Generation
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
variable {D : Completion → Prop} {r x : Completion}

/-- Every order comparison on the carrier is true at x. -/
def Forced (D : Completion → Prop) (x : Completion) :=
  ∀ f g, (∀ y, D y → app f y ≤ app g y) → app f x ≤ app g x

theorem forced_iff : Forced D x ↔ Hull (fun y => D y ∧ y ≤ x) x := by
  constructor
  · intro h p zero
    have k : app p x ≤ app (annihilator x) x := by
      apply h
      intro y hy
      by_cases t : y ≤ x
      · rw [zero _ ⟨hy,t⟩]
        exact embed_bot_le _
      rw [annihilator_apply_of_not_le t]
      exact le_embed_top _
    exact le_antisymm (k.trans_eq (annihilator_apply_of_le le_rfl)) (embed_bot_le _)
  intro h f g fg
  rw [← annihilator_apply_eq_bot,← comp_apply]
  apply h
  rintro y ⟨a,b⟩
  rw [comp_apply,annihilator_apply_eq_bot]
  exact (fg y a).trans (app_mono le_rfl b)

theorem forced_eq : Forced D x ↔
    ∀ f g, (∀ y, D y → app f y = app g y) → app f x = app g x := by
  refine ⟨fun h f g e => le_antisymm (h _ _ fun y d => (e y d).le)
    (h _ _ fun y d => (e y d).ge),fun h f g e => ?_⟩
  rw [← sup_eq_right,← sup_app]
  apply h
  intro y d
  rw [sup_app,sup_eq_right.mpr (e y d)]

theorem Forced.below (d : Forced D x) : ∃ y, D y ∧ y ≤ x := by
  by_contra v
  have h := (forced_iff.mp d) TOP fun y hy => (v ⟨y,hy⟩).elim
  rw [top_apply] at h
  exact Behavior.bot_ne_top (embedding.injective h.symm)

theorem forced_of_selectable (s : Selectable D) : Forced D x ↔ D x := by
  refine ⟨fun d => ?_,fun e _ _ k => k x e⟩
  obtain ⟨y,dy,l⟩ := d.below
  obtain ⟨_,p,a,b⟩ := (observed_maximum_hull_iff s).mpr dy
  have hull : Hull D x := fun f h => (forced_iff.mp d) _ fun z u => h z u.1
  have e := b x hull fun eq => a
    (le_antisymm ((app_mono le_rfl l).trans_eq eq) (embed_bot_le _))
  exact (le_antisymm l e) ▸ dy

theorem forced_domain (s : Supported D r) (d : ∀ y, D y → Domain r y) :
    Domain r x ↔ Forced D x := by
  refine ⟨fun u _ _ h => u.atPoint (s _ _ h),fun u => domain_iff.mpr fun f => ?_⟩
  exact forced_eq.mp u _ _ fun y e => domain_iff.mp (d y e) f

theorem domain_exact (t : Selectable D) (s : Supported D r) (d : ∀ y, D y → Domain r y) :
    Domain r x ↔ D x := (forced_domain s d).trans (forced_of_selectable t)

end Samples

end Hstar.Observation.Completion
