module

public import Hstar.KernelRun.Execution
public import Hstar.KernelQuote.Verifier
import Hstar.KernelQuote.Convergence

/-! # From a finite machine to uniform proof checking and search -/

@[expose] public section
namespace Hstar.KernelRun

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom

open KernelQuote

/-- The initial state may depend on the raw input. All later steps use the same block. -/
structure Machine where
  init : Reg
  loop : Block

namespace Machine

variable (m : Machine)

def Accepts (x : QuotedTree) := m.loop.Accepts (Reg.get x m.init)

def boot : Term := Expr.closeFin m.init.lower.bindFin.bindFin ▹ Term.bottom

def program := m.loop.program.comp m.boot

def check := curry m.program

theorem boot_spec (x : QuotedTree) :
    val m.boot ◇ quoteTree x = quoteTree (Reg.get x m.init) := by
  rw [boot,app_value,Expr.denote_closeFin,Expr.eval_bindFin_apply,Expr.eval_bindFin_apply]
  exact Reg.reads x _ rfl _

theorem live (x : QuotedTree) :
    val m.program ◇ quoteTree x ≠ ⊥ ↔ m.Accepts x := by
  rw [program,KernelQuote.comp_apply,boot_spec,Block.live]
  rfl

variable {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s)
include i j

theorem raw (x : QuotedTree) :
    Proves s (.nle (m.program ▹ Term.quoteTree x) BOT) ↔ m.Accepts x :=
  (Head.exact i j _).trans (m.live x)

theorem verify (g p : QuotedTree) :
    Proves s (.nle (m.check ▹ Term.quoteTree g ▹ Term.quoteTree p) BOT) ↔
    m.Accepts (.node g p) := by
  rw [Head.exact i j,app_value,app_value,check,curry_apply]
  exact m.live (.node g p)

theorem prove (g : QuotedTree) :
    Proves s (.nle (search m.check ▹ Term.quoteTree g) BOT) ↔
    ∃ p, m.Accepts (.node g p) := by
  simp only [search_iff i j,verify m i j]

end Machine

end Hstar.KernelRun
