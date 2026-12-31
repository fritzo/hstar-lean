module

public import Hstar.ExprQuotient
import Hstar.Oracle.CompletedLimits
import Hstar.Pair.JoinObstruction
public import Hstar.KernelQuote.HeadRules
import Hstar.KernelQuote.Convergence

/-! # Represent a family of positive answers by their joined quotations -/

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
open ExprQuotient (denote matchTerm matchTerm_self matchTerm_ne matchTerm_iSup)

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

end Hstar.KernelQuote
