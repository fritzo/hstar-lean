module

public import Hstar.Oracle.ScottSyntax
import Hstar.Oracle.Coupled
import Mathlib.Tactic.Bound.Init

/-! # Enumerating finite SKJ trees by closing the leaves under application -/

@[expose] public noncomputable section

namespace Hstar.ScottTree

open Observation (Behavior Completion)
open Observation.Behavior ClosedLambda
open Observation.Completion (embed embed_sup embed_bot_le app_embed embed_fixed iSup_app_embed)
local notation "J" => (Algebra.denote Term.j : Behavior)

def send := lam3 (v2 ⋆ (cst node ⋆ v1 ⋆ v0))
def cross := lam3 (v2 ⋆ (cst send ⋆ v1 ⋆ v0))
def grow := lam2 (cst J ⋆ (v0 ⋆ cst (tree .s)) ⋆
  (cst J ⋆ (v0 ⋆ cst (tree .k)) ⋆
  (cst J ⋆ (v0 ⋆ cst (tree .j)) ⋆ (v1 ⋆ (cst cross ⋆ v1 ⋆ v0)))))
def enumCode := fixed grow

theorem branch (r f : Behavior) (t : Term) :
    app (app (app cross r) f) (tree t) = app r (app (app send f) (tree t)) := by
  unfold cross
  beta

theorem emit (f : Behavior) (t u : Term) :
    app (app (app send f) (tree t)) (tree u) = app f (tree (.app t u)) := by
  rw [← node_apply]
  unfold send
  beta

theorem grow_le (r f : Behavior) (z : Completion) :
    embed (app (app grow r) f) ≤ z ↔
    embed (app f (tree .s)) ≤ z ∧ embed (app f (tree .k)) ≤ z ∧
    embed (app f (tree .j)) ≤ z ∧ embed (app r (app (app cross r) f)) ≤ z := by
  have h : app (app grow r) f = app (app J (app f (tree .s)))
      (app (app J (app f (tree .k)))
        (app (app J (app f (tree .j))) (app r (app (app cross r) f)))) := by unfold grow; beta
  simp only [h, j_apply, embed_sup, sup_le_iff]

theorem enum_le (f : Behavior) (z : Completion) :
    embed (app enumCode f) ≤ z ↔ ∀ t, embed (app f (tree t)) ≤ z := by
  constructor
  · intro h t
    induction t generalizing f with
    | s => rw [enumCode, fixed_unfold, grow_le] at h; exact h.1
    | k => rw [enumCode, fixed_unfold, grow_le] at h; exact h.2.1
    | j => rw [enumCode, fixed_unfold, grow_le] at h; exact h.2.2.1
    | app a b ha hb =>
      rw [enumCode, fixed_unfold, grow_le] at h
      have hl := ha _ h.2.2.2
      rw [branch] at hl
      simpa only [emit] using hb _ hl
  · intro h
    rw [← app_embed, enumCode, embed_fixed, iSup_app_embed]
    apply iSup_le
    intro n
    rw [app_embed]
    induction n generalizing f with
    | zero => rw [unfold, bot_apply]; exact embed_bot_le _
    | succ n ih =>
      rw [unfold, grow_le]
      refine ⟨h .s, h .k, h .j, ih _ fun a => ?_⟩
      rw [branch]
      apply ih
      intro b
      rw [emit]
      exact h _

end Hstar.ScottTree
