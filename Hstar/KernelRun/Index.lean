module

public import Hstar.KernelQuote.Residual
public import Hstar.KernelRun.Tape
import Hstar.KernelQuote.Enumeration
import Hstar.Oracle.CompletedLimits

/-! # The exact join of accepted pairs and projection to their statements -/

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
open ClosedLambda

/-! ## Erasing every proof from a collection by application to two constants -/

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

/-! ## One executable enumerates every accepted request, preserving correlations -/

namespace Archive

/-- The checker emits identity on success, divergence otherwise. -/
def Recognizes (f : Term) (P : QuotedTree → Prop) :=
  ∀ t, (P t → val f ◇ quoteTree t = val .identity) ∧
    (¬P t → val f ◇ quoteTree t = ⊥)

theorem machine (m : Machine) : Recognizes m.program m.Accepts := by
  intro t
  rw [Machine.program,KernelQuote.comp_apply,Machine.boot_spec]
  exact ⟨Block.result _ _,Block.failure _ _⟩

def emit (f : Term) := Expr.closeFin (.const f ⋆ v0 ⋆ v0).bindFin

def index (f : Term) := Generate.allTrees ▹ emit f

theorem emit_apply (f : Term) (t : Behavior) :
    val (emit f) ◇ t = val f ◇ t ◇ t := by
  simp only [emit,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
  rfl

theorem exact_index {f : Term} {P : QuotedTree → Prop} (h : Recognizes f P) :
    embed (val (index f)) = row P := by
  rw [index,app_value]
  have ok (t) (a : P t) : embed (val (emit f) ◇ quoteTree t) = denote t := by
    rw [emit_apply,(h t).1 a,Observation.Behavior.identity_apply]
    rfl
  apply le_antisymm
  · rw [Generate.all_le]
    intro t
    by_cases a : P t
    · rw [ok t a]
      exact (member P t).mpr a
    rw [emit_apply,(h t).2 a,bot_apply,bottom_embed]
    exact bot_le
  rw [row_le]
  intro t a
  rw [← ok t a]
  exact (Generate.all_le _ _).mp le_rfl t

variable {n : Nat} (d : Tape.Controller n)

def library := index (d.machine.program.comp Wire.tape)

theorem library_exact :
    embed (val (library d)) = row (fun t => d.Accepts (Wire.bits t)) := by
  apply exact_index
  intro t
  simp only [KernelQuote.comp_apply,Wire.tape_apply,← d.machine_iff]
  exact machine _ _

end Archive

end Hstar.KernelRun
