module

import Hstar.Oracle.Callback
import Hstar.Oracle.EquationReflection
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.GuardedGeneration

/-! # Boxing turns arbitrary relative comprehension into a single order comparison
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Upper
open Generation
local notation "BOT" => embed (⊥ : Behavior)

variable {D : Completion → Prop}

/-- Set names act on callbacks. -/
def joinBoxes (D P : Completion → Prop) :=
  ⨆ x : {x // D x ∧ P x}, app box x.val

def Contains (p x : Completion) := app box x ≤ p

def Full (D : Completion → Prop) :=
  ∀ P : Completion → Prop, ∃ p, ∀ x, D x → (Contains p x ↔ P x)

theorem adjunction (D P : Completion → Prop) (p : Completion) :
    joinBoxes D P ≤ p ↔ ∀ x, D x → P x → Contains p x :=
  ⟨fun h x a b => (le_iSup (fun y : {x // D x ∧ P x} => app box y.val) ⟨x,a,b⟩).trans h,
    fun h => iSup_le fun i => h _ i.property.1 i.property.2⟩

theorem exact (h : Isolated D) (P : Completion → Prop) {x : Completion} (a : D x) :
    Contains (joinBoxes D P) x ↔ P x := by
  refine ⟨fun b => ?_, (adjunction D P _).mp le_rfl x a⟩
  obtain ⟨f,hf⟩ := h x a
  by_contra v
  have u := app_mono b (le_refl (embed f))
  rw [box_at,joinBoxes,iSup_app_left] at u
  apply (hf x a).mp _ rfl
  refine le_antisymm (u.trans (iSup_le fun i => ?_)) (embed_bot_le _)
  rw [box_at]
  exact ((hf i.val i.property.1).mpr (fun e => v (e ▸ i.property.2))).le

theorem isolated_of_omit
    (a : ∀ x, D x → ∃ p, ∀ y, D y → (Contains p y ↔ y ≠ x)) : Isolated D := by
  apply isolated_of_singletons
  intro x hx
  obtain ⟨p,hp⟩ := a x hx
  have h : ¬ app box x ≤ p := fun e => (hp x hx).mp e rfl
  obtain ⟨f,hf⟩ := not_forall.mp (show ¬ ∀ f, app (app box x) f ≤ app p f from
    fun e => h (le_of_app_le e))
  rw [box_at] at hf
  obtain ⟨g,u,v⟩ := (separated_iff ..).mpr hf
  refine ⟨comp g f,fun y hy => ?_⟩
  rw [comp_apply]
  constructor
  · rintro e rfl
    exact Behavior.bot_ne_top (embedding.injective (e.symm.trans u))
  intro e
  have k := app_mono ((hp y hy).mpr e) (le_refl f)
  rw [box_at] at k
  exact le_antisymm ((app_mono le_rfl k).trans_eq v) (embed_bot_le _)

theorem full_iff : Full D ↔ Isolated D :=
  ⟨fun h => isolated_of_omit fun x _ => h (· ≠ x),
    fun h P => ⟨_,fun _ a => exact h P a⟩⟩

theorem powerset (D : Completion → Prop) : Full D ↔ HasKernels D :=
  full_iff.trans hasKernels_iff.symm

theorem generated (h : Isolated D) (P Q : Completion → Prop) :
    joinBoxes D P ≤ joinBoxes D Q ↔ ∀ x, D x → P x → Q x := by
  rw [adjunction]
  exact forall_congr' fun _ => forall_congr' fun a => imp_congr_right fun _ => exact h Q a

end Upper

end Hstar.Observation.Completion.Reflection
