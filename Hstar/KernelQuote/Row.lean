module

public import Hstar.ExprQuotient
public import Hstar.KernelQuote.Convergence
import Hstar.Oracle.CompletedLimits
import Hstar.Pair.JoinObstruction

/-! # Rows of positive answers and their left quotients -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app
open Observation.Completion.Reflection.Work hiding embed
local notation "BOT" => Term.bottom
open Observation (Completion)
open Observation.Completion (embed embedding embed_bot_le app_embed)
open ExprQuotient (denote matchTerm matchTerm_self matchTerm_ne matchTerm_iSup app_iSup_left)
local infixl:70 " ◆ " => Observation.Completion.app

/-! ## Represent a family of positive answers by their joined quotations -/

def row (P : QuotedTree → Prop) : Completion := ⨆ t ∈ {u | P u}, denote t

theorem row_le {P : QuotedTree → Prop} {z : Completion} :
    row P ≤ z ↔ ∀ t, P t → denote t ≤ z := by
  simp only [row,iSup_le_iff, Set.mem_ofPred_eq]

theorem member (P : QuotedTree → Prop) (t : QuotedTree) :
    denote t ≤ row P ↔ P t := ExprQuotient.denote_le_biSup_iff {u | P u} t

theorem inclusion (P Q : QuotedTree → Prop) :
    row P ≤ row Q ↔ ∀ t, P t → Q t := by
  simp only [row_le,member]

theorem same (P Q : QuotedTree → Prop) : row P = row Q ↔ ∀ t, P t ↔ Q t := by
  rw [le_antisymm_iff,inclusion,inclusion]
  exact ⟨fun h t => ⟨h.1 t,h.2 t⟩,fun h => ⟨fun t => (h t).mp,fun t => (h t).mpr⟩⟩

theorem bottom_embed : embed (⊥ : Behavior) = (⊥ : Completion) :=
  le_antisymm (embed_bot_le _) bot_le

theorem read_row (P : QuotedTree → Prop) (t : QuotedTree) (x : Term)
    (e : embed (val x) = row P) :
    val (matchTerm t) ◇ val x ≠ ⊥ ↔ P t := by
  constructor
  · intro h
    by_contra k
    apply h
    apply embedding.injective
    change embed _ = embed _
    rw [← app_embed,e,bottom_embed,row,matchTerm_iSup]
    apply le_bot_iff.mp
    apply iSup_le
    intro a
    rw [matchTerm_iSup]
    apply iSup_le
    intro ha
    exact (matchTerm_ne (t := t) (t' := a) (fun d => k (d ▸ ha))).le
  intro h k
  have m := Observation.Completion.app_mono (le_refl (embed (val (matchTerm t))))
    ((member P t).mpr h)
  rw [matchTerm_self,← e,app_embed,k] at m
  exact identity_ne_bot (embedding.injective (le_antisymm m (embed_bot_le _)))

theorem derive_member {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s)
    {P : QuotedTree → Prop} (t : QuotedTree) {x : Term} (e : embed (val x) = row P) :
    Proves s (.nle (matchTerm t ▹ x) BOT) ↔ P t := by
  rw [Head.exact i j]
  exact read_row P t x e

/-! ## Taking a left quotient by applying a row to two arguments -/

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
