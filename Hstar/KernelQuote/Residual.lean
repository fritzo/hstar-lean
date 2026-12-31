module

public import Hstar.KernelQuote.Row
import Hstar.Oracle.CompletedLimits

/-! # Taking a left quotient by applying a row to two arguments -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

local notation "BOT" => Term.bottom

open Observation (Completion)
open Observation.Completion (embed app_embed)
open ExprQuotient (denote matchTerm matchTerm_self matchTerm_ne app_iSup_left)
local infixl:70 " ◆ " => Observation.Completion.app

/-- One letter acts on a language by supplying two arguments. -/
noncomputable def after (a : QuotedTree) (r : Completion) : Completion :=
  r ◆ (⊥ : Completion) ◆ embed (val (matchTerm a))

def advance (a : QuotedTree) (x : Term) : Term := x ▹ BOT ▹ matchTerm a

theorem advance_value (a : QuotedTree) (x : Term) :
    embed (val (advance a x)) = after a (embed (val x)) := by
  rw [after,← bottom_embed, app_embed, app_embed]
  change embed (val x ◇ val BOT ◇ _) = _
  rw [denote_bottom]

theorem after_leaf (a : QuotedTree) : after a (denote .leaf) = ⊥ := by
  rw [after,← bottom_embed]
  change embed (quoteTree .leaf) ◆ embed ⊥ ◆ _ = _
  rw [app_embed,app_embed,quotedLeaf_apply]

theorem after_node (a b t : QuotedTree) :
    after a (denote (.node b t)) = (embed (val (matchTerm a)) ◆ denote b) ◆ denote t := by
  rw [after,← bottom_embed]
  change embed (quoteTree (.node b t)) ◆ embed ⊥ ◆ _ =
    (_ ◆ embed (quoteTree b)) ◆ embed (quoteTree t)
  rw [app_embed,app_embed,quoteTree_node_apply,app_embed,app_embed]

theorem after_hit (a t : QuotedTree) :
    after a (denote (.node a t)) = denote t := by
  rw [after_node,matchTerm_self]
  change embed _ ◆ embed (quoteTree t) = _
  rw [app_embed]
  change embed (Algebra.app (val .identity) (quoteTree t)) = _
  rw [Algebra.identity_apply]
  rfl

theorem after_miss {a b : QuotedTree} (h : b ≠ a) (t : QuotedTree) :
    after a (denote (.node b t)) = ⊥ := by
  rw [after_node,matchTerm_ne h,← bottom_embed]
  change embed _ ◆ embed (quoteTree t) = _
  rw [app_embed,bot_apply]

theorem after_row (P : QuotedTree → Prop) (a : QuotedTree) :
    after a (row P) = row (fun t => P (.node a t)) := by
  apply le_antisymm
  · unfold after row
    rw [app_iSup_left,app_iSup_left]
    apply iSup_le
    intro b
    rw [app_iSup_left,app_iSup_left]
    apply iSup_le
    intro h
    change after a (denote b) ≤ row (fun t => P (.node a t))
    cases b with
    | leaf => rw [after_leaf]; exact bot_le
    | node c d =>
      by_cases k : c = a
      · subst c
        rw [after_hit]
        exact (member _ _).mpr h
      rw [after_miss k]
      exact bot_le
  rw [row_le]
  intro t ht
  rw [← after_hit a t]
  unfold after
  exact Observation.Completion.app_mono
    (Observation.Completion.app_mono ((member P _).mpr ht) le_rfl) le_rfl

end Hstar.KernelQuote
