module

import Mathlib.Data.Set.Finite.Basic

public import Hstar.Oracle.ListCase
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.UniqueFix
import Hstar.Oracle.FiniteRange

/-! # A fold checking the Boolean choice at every list cell -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k
local notation "S" => Term.s
local notation "L" => (Term.c ▹ Term.b)
local notation "R" => (Term.k ▹ Term.identity)
local notation "Y" => Term.leastFixedPoint
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

theorem range (t : Completion) : value tag •ₐ t = BOT ∨ value tag •ₐ t = value K ∨
    value tag •ₐ t = value R ∨ value tag •ₐ t = TOP := by
  have finite : (Set.range (Behavior.app Behavior.boolCast)).Finite := by
    refine (show Set.Finite ({⊥, Algebra.denote K, Behavior.falseSelector,
      Top.top} : Set Behavior) by simp).subset ?_
    rintro _ ⟨x,rfl⟩
    exact (Behavior.boolCast_fixed_iff _).mp (Behavior.boolCast_idempotent x)
  rw [tag,value_comp,comp_apply]
  obtain ⟨x,h⟩ := app_of_finite_range _ finite (value (branch (K ▹ (K ▹ R))) •ₐ t)
  have i : value R = embed Behavior.falseSelector := by rw [value_app]; unfold value; rw [app_embed]; rfl
  rw [i]
  change embed Behavior.boolCast •ₐ _ = _ ∨ embed Behavior.boolCast •ₐ _ = _ ∨
    embed Behavior.boolCast •ₐ _ = _ ∨ embed Behavior.boolCast •ₐ _ = _
  rw [h]
  rcases (Behavior.boolCast_fixed_iff _).mp (Behavior.boolCast_idempotent x.val) with
    e|e|e|e
  · exact .inl (congrArg embed e)
  · exact .inr (.inl (congrArg embed e))
  · exact .inr (.inr (.inl (congrArg embed e)))
  exact .inr (.inr (.inr (congrArg embed e)))

def layer (z op : Term) :=
  (S ▹ (S ▹ tag ▹ (K ▹ z))) ◆ (S ▹ (op ◆ head)) ◆ (L ▹ rest)

def fold (z op : Term) := Y ▹ layer z op

theorem layer_at (z op : Term) (f x : Completion) :
    value (layer z op) •ₐ f •ₐ x = value tag •ₐ x •ₐ value z •ₐ
      (value op •ₐ (value head •ₐ x) •ₐ (f •ₐ (value rest •ₐ x))) := by
  simp only [layer,value_comp,value_app,comp_apply,vb,vs,vc,vk]

theorem unfold_fold (z op : Term) :
    value (fold z op) = value (layer z op) •ₐ value (fold z op) := by
  rw [fold,value_app]
  exact UniqueFix.unfold _

theorem fold_at (z op : Term) (x : Completion) :
    value (fold z op) •ₐ x = value tag •ₐ x •ₐ value z •ₐ
      (value op •ₐ (value head •ₐ x) •ₐ (value (fold z op) •ₐ (value rest •ₐ x))) := by
  conv => lhs; rw [unfold_fold,layer_at]

theorem empty (z op : Term) : value (fold z op) •ₐ value K = value z := by
  rw [fold_at,tag_nil,vk]

theorem full (z op : Term) (a t : Completion) : value (fold z op) •ₐ put a t =
    value op •ₐ a •ₐ (value (fold z op) •ₐ t) := by
  rw [fold_at,tag_cons,vr,head_at,rest_at]

end Hstar.Observation.Completion.ScottData
