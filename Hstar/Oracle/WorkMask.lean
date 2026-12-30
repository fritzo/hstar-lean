module

public import Hstar.Oracle.WorkFusionKeys
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.WorkZero

/-! # Zero guards as native closures ordered by reverse inclusion
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
open Flat
open Flat.Exchange (meaning)
open DataTerms (value value_app value_comp)
open Shallow.Basis (concrete)
open Formal (push first second)
open Flat.Spell (atom deny neg)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "Y" => Term.leastFixedPoint
local notation "T" => Spell.top
local notation "v(" x ")" => value x
local notation "V" => Term.closure
local notation "D" => Term.div
namespace Fusion
open Reflection.Complement (div_zero div_top)
local notation "M" => mask
local notation "bot" => Completion.embed (⊥ : Behavior)
local notation "top" => Completion.embed (Top.top : Behavior)
local notation "dv" => Completion.embed Behavior.div
local notation "vc" => Completion.embed (Algebra.denote Term.closure)
local notation "yc" => Completion.embed (Algebra.denote Term.leastFixedPoint)

theorem act (x : Term) (p : Completion) : app v(M x) p = v(D ◆ x) ⊔ p := by
  rw [mask_value,j_apply,value_comp]
  rfl

theorem closed_mask (x : Term) : app vc v(M x) = v(M x) := by
  apply closure_of_extensive
  · intro y
    rw [act]
    exact le_sup_right
  intro y
  rw [act,act,← sup_assoc,sup_idem]

theorem least_mask (x : Term) : app yc v(M x) = v(D ◆ x) := by
  refine le_antisymm (Y_le ?_) ?_
  · rw [act,sup_idem]
  have k := UniqueFix.unfold v(M x)
  rw [k,act]
  exact le_sup_left

theorem bottom_mask (x : Term) : app v(M x) bot = v(D ◆ x) := by
  rw [act,sup_eq_left.mpr (embed_bot_le _)]

theorem mask_order (x y : Term) : v(M y) ≤ v(M x) ↔ v(y) ≤ v(D ◆ x) := by
  rw [value_comp,show v(D) = dv from rfl,← guarded_zero]
  constructor
  · intro h e k
    have t := app_mono (app_mono h (le_refl bot)) (le_refl e)
    rw [bottom_mask,bottom_mask,value_comp,value_comp,comp_apply,comp_apply,k,
      show v(D) = dv from rfl,div_zero] at t
    by_contra j
    rw [(div_top _).mpr j] at t
    exact Complement.apart (le_antisymm (embed_bot_le _) t)
  intro h
  apply le_of_app_le
  intro p
  rw [act,act]
  refine sup_le_sup ?_ le_rfl
  rw [value_comp,value_comp,show v(D) = dv from rfl]
  apply le_of_app_le
  intro e
  rw [comp_apply,comp_apply]
  by_cases k : app v(x) e = bot
  · rw [h _ k,k]
  rw [(div_top _).mpr k]
  exact le_embed_top _

theorem split (x y : Completion) : app dv (x ⊔ y) = app dv x ⊔ app dv y := by
  refine le_antisymm ?_ (sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right))
  by_cases e : x = bot
  · rw [e,sup_eq_right.mpr (embed_bot_le _)]
    exact le_sup_right
  exact (le_embed_top _).trans (((div_top _).mpr e).ge.trans le_sup_left)

theorem mask_join (x y : Term) : v(M (x.join y)) = comp v(M x) v(M y) := by
  apply ext_app
  intro z
  rw [comp_apply,act,act,act,← sup_assoc]
  congr 1
  apply ext_app
  intro e
  simp only [value_comp,comp_apply,join_value,sup_app,show v(D) = dv from rfl,split]

end Fusion

end Hstar.Observation.Completion.Reflection.Work
