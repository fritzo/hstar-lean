module

public import Hstar.Oracle.TestBand
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.LaxTest

/-! # Orientation matters for recognizing a test -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Dependent
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "SEMI" => embed Behavior.rawSemi
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => comp
local notation "B" => embed (Algebra.denote Term.b)
local notation "D" => embed Behavior.div
open Reflection.Complement (div_zero div_top)

theorem reverse_fails : B ⋅ D ≤ D ∧ ¬ D ≤ B ⋅ D := by
  constructor
  · apply le_of_app_le
    intro f
    apply le_of_app_le
    intro x
    change (D ◆ f) ⋅ x ≤ _
    rw [comp_apply]
    by_cases h : f = BOT
    · rw [h,bot_apply,div_zero,bot_apply]
    rw [(div_top f).mpr h,top_apply]
    exact le_embed_top _
  intro h
  have k : D ⋅ I ⋅ BOT ≤ (D ◆ I) ⋅ BOT := app_mono (app_mono h le_rfl) le_rfl
  rw [(div_top _).mpr (Ne.symm bot_ne_id),top_apply,comp_apply,identity_apply,div_zero] at k
  exact bot_ne_top (le_antisymm (embed_bot_le _) k)

theorem finite_lax (p : Behavior) :
    p ≤ Behavior.app (Algebra.denote Term.b) p ↔ Behavior.app Behavior.rawSemi p = p := by
  rw [← embed_le_iff,← app_embed,Choice.row,app_embed]
  exact embedding.injective.eq_iff

theorem finite_rows (p : Behavior) :
    p ≤ Algebra.comp (Algebra.denote Term.b) p ↔ Algebra.comp Behavior.rawSemi p = p := by
  have k (f g : Behavior) : embed (Algebra.comp f g) = embed f ◆ embed g := by
    rw [comp,app_embed,app_embed]
    rfl
  rw [← embed_le_iff,k,Choice.rows,Test,← k]
  exact embedding.injective.eq_iff

end Dependent
end Hstar.Observation.Completion
