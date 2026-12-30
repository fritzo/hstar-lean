module

public import Hstar.Oracle.UniqueSeed
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.ConjunctionBounds
public import Hstar.Oracle.FiniteConversion
import Hstar.Oracle.MergeSwitch
import Hstar.Oracle.UniqueProjection

/-! # Two obstructions to rules for unique solutions
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

theorem UniqueFix.strict {f : Completion} (u : UniqueFix f) (h : app f BOT = BOT) :
    f = BOT := by
  refine le_antisymm ((iSup_embed_below f).ge.trans (iSup_le fun b => ?_)) (embed_bot_le _)
  by_cases e : b.val = ⊥
  · rw [e]
  have h0 := (embed_le_iff _ _).mp ((embed_app_le b.property (le_refl BOT)).trans h.le)
  have ht := embed_app_le b.property (le_refl TOP)
  rw [Behavior.app_top_eq_top_of_strict_of_ne_bot b.val (le_bot_iff.mp h0) e] at ht
  exact (le_embed_top _).trans (u ht h.le)

namespace Seeded
open Shallow.Basis (concrete hd_pair tl_pair)
open DataTerms Reflection.Merge
open Reflection.Formal (first second pointwise)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl

/-- A feedback channel whose control field is reset at every step. -/
def reset : Term := .comp (.app .pair .bottom) (pointwise first second)

theorem reset_at (x : Completion) :
    app (value reset) x = pair BOT (app (app hd x) (app tl x)) := by
  rw [reset,value_comp,comp_apply,value_app,value_bot,point_at,value_first,value_second]
  rfl

theorem reset_square : comp (value reset) (value reset) = app K (pair BOT BOT) := by
  apply ext_app
  intro x
  rw [comp_apply,reset_at,reset_at,hd_pair,bot_apply,k_apply]

theorem reset_unique : UniqueFix (value reset) :=
  UniqueFix.square.mp (reset_square.symm ▸ UniqueFix.constant _)

theorem reset_bound : app (value reset) (pair I BOT) ≤ pair I BOT := by
  rw [reset_at,hd_pair,tl_pair,identity_apply]
  exact app_mono (app_mono le_rfl (embed_bot_le _)) le_rfl

theorem reset_fails : ¬ UniqueFix (app K (pair I BOT) ⊔ value reset) := by
  intro u
  let a := pair I BOT
  let b := pair BOT TOP
  have ha : I ≤ app hd (a ⊔ b) := (hd_pair _ _).ge.trans (app_mono le_rfl le_sup_left)
  have hb : TOP ≤ app tl (a ⊔ b) := (tl_pair _ _).ge.trans (app_mono le_rfl le_sup_right)
  have h : b ≤ app (value reset) (a ⊔ b) := by
    rw [reset_at]
    exact app_mono le_rfl ((identity_apply _).ge.trans (app_mono ha hb))
  have e : a ⊔ b ≤ a :=
    u (by rw [sup_app,k_apply]; exact sup_le_sup le_rfl h)
      (by rw [sup_app,k_apply]; exact sup_le le_rfl reset_bound)
  have d := app_mono (le_refl tl) (le_sup_right.trans e)
  change app tl (pair BOT TOP) ≤ app tl (pair I BOT) at d
  rw [tl_pair,tl_pair] at d
  exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) d))

theorem counterexample : ∃ f g : Completion, UniqueFix f ∧ ¬ Seeded f ∧ UniqueFix g ∧
    comp f g ≤ comp g f ∧ ¬ UniqueFix (f ⊔ g) := by
  refine ⟨value reset,app K (pair I BOT),reset_unique,
    fun s => reset_fails (iff_unique.mp s _),UniqueFix.constant _,?_,?_⟩
  · apply le_of_app_le
    intro x
    rw [comp_apply,comp_apply,k_apply,k_apply]
    exact reset_bound
  rw [sup_comm]
  exact reset_fails

end Seeded
end Hstar.Observation.Completion
