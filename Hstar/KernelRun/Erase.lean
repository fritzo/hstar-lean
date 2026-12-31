module

public import Hstar.KernelQuote.Residual
import Hstar.Oracle.CompletedLimits

/-! # Erasing every proof from a collection by application to two constants -/

@[expose] public section
namespace Hstar.KernelRun


open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work hiding embed
local notation "BOT" => Term.bottom

open KernelQuote
open Observation (Completion)
open Observation.Completion (embed app_embed)
open ExprQuotient (denote app_iSup_left matchTerm)
local infixl:70 " ◆ " => Observation.Completion.app

namespace Archive

def statements (P : QuotedTree → Prop) (g : QuotedTree) := ∃ p, P (.node g p)

noncomputable def erase (x : Completion) := x ◆ (⊥ : Completion) ◆ embed (val .k)

def forget (x : Term) : Term := x ▹ BOT ▹ .k

theorem forget_value (x : Term) : embed (val (forget x)) = erase (embed (val x)) := by
  rw [erase,← bottom_embed,app_embed,app_embed]
  change embed (val x ◇ val BOT ◇ _) = _
  rw [denote_bottom]

theorem erase_leaf : erase (denote .leaf) = ⊥ := by
  rw [erase,← bottom_embed]
  change embed (quoteTree .leaf) ◆ embed ⊥ ◆ _ = _
  rw [app_embed,app_embed,quotedLeaf_apply]

theorem erase_pair (g p : QuotedTree) : erase (denote (.node g p)) = denote g := by
  rw [erase,← bottom_embed]
  change embed (quoteTree (.node g p)) ◆ embed ⊥ ◆ _ = _
  rw [app_embed,app_embed,quoteTree_node_apply,k_apply]
  rfl

theorem erase_row (P : QuotedTree → Prop) : erase (row P) = row (statements P) := by
  apply le_antisymm
  · unfold erase row
    rw [app_iSup_left,app_iSup_left]
    apply iSup_le
    intro t
    rw [app_iSup_left,app_iSup_left]
    apply iSup_le
    intro h
    change erase (denote t) ≤ row (statements P)
    cases t with
    | leaf => rw [erase_leaf]; exact bot_le
    | node g p =>
      rw [erase_pair]
      exact (member _ _).mpr ⟨p,h⟩
  rw [row_le]
  rintro g ⟨p,h⟩
  rw [← erase_pair g p]
  unfold erase
  exact Observation.Completion.app_mono
    (Observation.Completion.app_mono ((member P _).mpr h) le_rfl) le_rfl

theorem extract {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s)
    {P : QuotedTree → Prop} {x : Term} (e : embed (val x) = row P) (g : QuotedTree) :
    Proves s (.nle (matchTerm g ▹ forget x) BOT) ↔ ∃ p, P (.node g p) :=
  derive_member i j g (P := statements P) (by rw [forget_value,e,erase_row])

theorem recover {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s)
    {P : QuotedTree → Prop} {x : Term} (e : embed (val x) = row P) (g p : QuotedTree) :
    Proves s (.nle (matchTerm p ▹ advance g x) BOT) ↔ P (.node g p) :=
  derive_member i j p (P := fun t => P (.node g t)) (by rw [advance_value,e,after_row])

end Archive

end Hstar.KernelRun
