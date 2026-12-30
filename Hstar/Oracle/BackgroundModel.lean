module

public import Hstar.Oracle.PositiveBounds
public import Hstar.Oracle.LoopAgreement
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.TripleFeedback

/-! # Checking the positive hypotheses on all completed programs
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Background
open Audit.Calculation
open Audit.Short (blue flip)
open DataTerms (value)
open Hstar.Algebra
attribute [local instance] Loop.algebra
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "v(" t ")" => (Algebra.denote t : Completion)
local notation "I" => v(Term.identity)
local notation "B" => v(blue)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)

theorem left (x : Completion) : B ⬝ I ⬝ x = x := by
  apply ext_app
  intro t
  change B ⬝ I ⬝ x ⬝ t = x ⬝ t
  rw [Audit.Short.blue_at,Algebra.identity_apply]

theorem exchange : Audit.Calculation.Exchange Completion := by
  intro x y z
  apply ext_app
  intro t
  let c := v(flip)
  change B ⬝ (c ⬝ x ⬝ y) ⬝ z ⬝ t = c ⬝ (B ⬝ x ⬝ z) ⬝ y ⬝ t
  simp only [c,Audit.Short.blue_at,Audit.Short.flip_at]

theorem rearranges : Rearranges Completion := by
  intro i
  rw [(normalize exchange i).1,(normalize exchange i).2,Loop.denote,Loop.denote]
  let j := i.castSucc.castSucc
  let p := Audit.Short.law j
  have m : p ∈ List.ofFn Audit.Short.law := List.mem_ofFn.mpr ⟨j,rfl⟩
  have t : Mixed.Derives Pairs.Feedback.short (.eq p.1 p.2) :=
    by
      have k : Mixed.law (UnaryHorn.closedPair p) ∈ Mixed.given Audit.Short.law :=
        List.mem_map_of_mem (f := fun z => Mixed.law (UnaryHorn.closedPair z)) m
      exact Mixed.Derives.fire (rules := Pairs.Feedback.short)
        (List.mem_append_left Pairs.Feedback.common k) (fun _ => .k) (fun _ h => by cases h)
  exact ((Pairs.Feedback.short_iff _).mp t).sound Pairs.Feedback.model

theorem endpoints : Endpoints Completion BOT TOP where
  least := by
    rw [curry_id left,Loop.denote]
    exact congrArg embed Behavior.denote_bottom
  low x := (j_apply x BOT).trans (sup_eq_left.mpr (embed_bot_le _))
  high x := (j_apply x TOP).trans (sup_eq_right.mpr (le_embed_top _))
  collapse x u w := by
    change app x BOT = x at u
    change app x TOP = TOP at w
    rcases double_bot (x := x) (by rw [u,u]) with h|h
    · exact h
    rw [le_antisymm h (embed_bot_le x)] at w ⊢
    rwa [bot_apply] at w
  lo_absorb := ext_app fun x => (bot_apply x).trans (k_apply BOT x).symm
  hi_absorb := ext_app fun x => (top_apply x).trans (k_apply TOP x).symm

end Background

end Flat

end Hstar.Observation.Completion.Reflection
