module

public import Hstar.Oracle.Bind
import Hstar.Oracle.Coupled
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedClosure

/-! # Algebra of the accessible semiset -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

local notation "BOOX" => embed Behavior.rawBoox
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)

theorem iSup_app_left {ι : Sort*} (f : ι → Completion) (x : Completion) :
    app (⨆ i, f i) x = ⨆ i, app (f i) x := by
  refine le_antisymm (iSup_le fun a => iSup_le fun b => ?_)
    (iSup_le fun i => app_mono (le_iSup f i) le_rfl)
  have h := embed_app_le a.property (le_refl (embed b.val))
  rw [iSup_app_embed] at h
  exact h.trans (iSup_mono fun _ => app_mono le_rfl b.property)

theorem enumeration_callback (p : Behavior → Prop) (f : Completion) :
    app (enumeration p) f = ⨆ x, ⨆ (_ : p x), app f (embed x) := by
  have h (x : Behavior) : app (embed (Behavior.box x)) f = app f (embed x) := by
    approximate_completion
    exact Behavior.box_apply _ _
  simp only [enumeration, iSup_app_left, h]

theorem enumeration_additive (p : Behavior → Prop) : Additive (enumeration p) := by
  constructor
  · rw [enumeration_callback]
    exact le_antisymm (iSup_le fun x => iSup_le fun _ => (bot_apply _).le) (embed_bot_le _)
  · intro x y
    refine le_antisymm ?_ (sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right))
    simp only [enumeration_callback, sup_app]
    exact iSup_le fun a => iSup_le fun ha => sup_le_sup
      (le_iSup_of_le a (le_iSup_of_le ha le_rfl)) (le_iSup_of_le a (le_iSup_of_le ha le_rfl))

theorem wellFoundedPart_additive (r : Behavior) : Additive (wellFoundedPart r) := by
  rw [wellFoundedPart_eq]
  exact enumeration_additive _

theorem wellFoundedPart_boox (r : Behavior) :
    app BOOX (wellFoundedPart r) = wellFoundedPart r := by
  have hi (x : Completion) : app BOOX (app BOOX x) = app BOOX x := by
    approximate_completion
    exact Behavior.rawBoox_idempotent _
  have he (x : Completion) : x ≤ app BOOX x := by
    approximate_completion
    exact Behavior.rawBoox_extensive _
  apply le_antisymm _ (he _)
  rw [bind_reflect, hi]
  exact (bind_reflect _ _).mp le_rfl

theorem enumeration_not_closure (p : Behavior → Prop) :
    app (embed (Algebra.denote .closure)) (enumeration p) ≠ enumeration p := by
  intro h
  have he := extensive h (app K I)
  rw [enumeration_callback] at he
  have hu : app K I ≤ I := he.trans (iSup_le fun x => iSup_le fun _ => (k_apply _ _).le)
  have hh := app_mono hu (le_refl BOT)
  rw [k_apply, identity_apply, embed_le_iff] at hh
  exact Plotkin.idB_ne_bot (le_antisymm hh _root_.bot_le)

theorem enumeration_surjective {p : Behavior → Prop} (h : ∃ x, p x) (a : Completion) :
    app (enumeration p) (app K a) = a := by
  obtain ⟨x, hx⟩ := h
  rw [enumeration_callback]
  exact le_antisymm (iSup_le fun b => iSup_le fun _ => (k_apply _ _).le)
    (le_iSup_of_le x (le_iSup_of_le hx (k_apply _ _).ge))

end Hstar.Observation.Completion
