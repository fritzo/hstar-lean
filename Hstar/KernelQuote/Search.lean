module

public import Hstar.KernelQuote.Generator
public import Hstar.KernelQuote.HeadRules
import Hstar.KernelQuote.Convergence
import Hstar.KernelQuote.Enumeration

/-! # Existential proof search over all syntax by one Horn judgment -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior ClosedLambda
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom

/-- All dependence on the witness stays underneath the callback. -/
def search (check : Term) := Generate.allTrees.comp check

theorem comp_apply (f g : Term) (x : Behavior) :
    val (f.comp g) ◇ x = val f ◇ (val g ◇ x) :=
  Algebra.comp_apply (val f) (val g) x

theorem app_value (x y : Term) : val (x ▹ y) = val x ◇ val y := rfl

variable {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s)
include i j

theorem search_iff (check goal : Term) :
    Proves s (.nle (search check ▹ goal) BOT) ↔
      ∃ w, Proves s (.nle (check ▹ goal ▹ Term.quoteTree w) BOT) := by
  simp only [Head.exact i j,app_value,search,comp_apply,Generate.live,quoteTree]

end Hstar.KernelQuote
