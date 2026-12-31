module

public import Hstar.KernelQuote.Search
public import Hstar.KernelQuote.Marker
public import Hstar.KernelQuote.Row
import Hstar.KernelQuote.Enumeration

/-! # A finite collector for all positive answers -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior ClosedLambda
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work hiding embed
local notation "BOT" => Term.bottom

open Observation.Completion (embed embed_bot_le)
open ExprQuotient (denote)

def keep (f : Term) : Term := Expr.closeFin
  (.const f ⋆ v1 ⋆ v0 ⋆ v0 ⋆ .const .bottom).bindFin.bindFin

theorem keep_apply (f : Term) (x w : Behavior) :
    val (keep f) ◇ x ◇ w = val f ◇ x ◇ w ◇ w ◇ val BOT := by
  simp only [keep, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval]
  rfl

theorem collect (f x : Term) (P : QuotedTree → Prop)
    (m : ∀ t, Marks (P t) (val f ◇ val x ◇ quoteTree t)) :
    embed (val (search (keep f) ▹ x)) = row P := by
  rw [app_value,search,comp_apply]
  have key (t : QuotedTree) (h : P t) :
      embed (val (keep f) ◇ val x ◇ quoteTree t) = denote t := by
    rw [keep_apply,(m t).1 h,k_apply]
    rfl
  apply le_antisymm
  · rw [Generate.all_le]
    intro t
    by_cases h : P t
    · rw [key t h]
      exact (member P t).mpr h
    rw [keep_apply,(m t).2 h,bot_apply,bot_apply,bottom_embed]
    exact bot_le
  rw [row_le]
  intro t ht
  rw [← key t ht]
  exact (Generate.all_le _ _).mp le_rfl t

end Hstar.KernelQuote
