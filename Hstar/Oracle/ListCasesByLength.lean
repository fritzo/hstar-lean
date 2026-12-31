module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Callback
public import Hstar.Oracle.ListCase

/-! # Arbitrary completed tables indexed by the length of a finite list -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "C" => Term.c
local notation "S" => Term.s
local notation "BOT" => embed (⊥ : Behavior)

def check : ℕ → Term
  | 0 => eval Term.bottom ◆ eval I ◆ tag
  | n + 1 => S ▹ (eval Term.bottom ◆ tag) ▹ (check n ◆ rest)

theorem is_empty (t : Completion) :
    value (check 0) •ₐ t = value tag •ₐ t •ₐ value I •ₐ BOT := by
  rw [check,value_comp,value_comp,comp_apply,comp_apply,eval_at,eval_at,DataTerms.value_bot]

theorem is_next (n : ℕ) (t : Completion) :
    value (check (n + 1)) •ₐ t = value tag •ₐ t •ₐ BOT •ₐ (value (check n) •ₐ (value rest •ₐ t)) := by
  rw [check,value_app,value_app,vs,value_comp,comp_apply,eval_at,value_comp,comp_apply,
    DataTerms.value_bot]

theorem by_length (n : ℕ) (xs : List Completion) :
    value (check n) •ₐ encode xs = if n = xs.length then value I else BOT := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => rw [is_empty,encode,tag_nil,vk]; simp
    | cons a xs => rw [is_empty,encode,tag_cons,vr]; simp
  | succ n ih =>
    cases xs with
    | nil => rw [is_next,encode,tag_nil,vk]; simp
    | cons a xs => rw [is_next,encode,tag_cons,vr,rest_at,ih]; simp

def lookup (f : ℕ → Completion) := ⨆ n, value C •ₐ value (check n) •ₐ f n

theorem lookup_at (f : ℕ → Completion) (xs : List Completion) :
    lookup f •ₐ encode xs = f xs.length := by
  rw [lookup,iSup_app_left]
  refine le_antisymm (iSup_le fun n => ?_) (le_iSup_of_le xs.length ?_)
  · rw [vc,by_length]
    split
    · next i => rw [i,vi]
    rw [bot_apply]
    exact embed_bot_le _
  rw [vc,by_length,ite_eq_left rfl,vi]

end Hstar.Observation.Completion.ScottData
