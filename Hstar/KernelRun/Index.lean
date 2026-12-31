module

public import Hstar.KernelQuote.Row
public import Hstar.KernelRun.Control
import Hstar.KernelQuote.Enumeration

/-! # One executable enumerates every accepted request, preserving correlations -/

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
open ClosedLambda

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
