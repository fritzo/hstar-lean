module

public import Hstar.KernelRun.Control
public import Hstar.KernelRun.Driver
import Hstar.KernelQuote.Convergence

/-! # Uniform proof checking and proof search from a binary executable -/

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
namespace Tape.Controller
variable {n : Nat} (d : Controller n)

def verifier : Term := curry (d.machine.program.comp Wire.tape)

theorem executable {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s)
    (g w : QuotedTree) :
    Proves s (.nle (d.verifier ▹ Term.quoteTree g ▹ Term.quoteTree w) BOT) ↔
      d.Accepts (Wire.bits (.node g w)) := by
  rw [Head.exact i j,app_value,app_value,verifier,curry_apply,KernelQuote.comp_apply]
  change val d.machine.program ◇ (val Wire.tape ◇ quoteTree (.node g w)) ≠ ⊥ ↔ _
  rw [Wire.tape_apply,Machine.live,machine_iff]

theorem search_iff {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s) (g : QuotedTree) :
    Proves s (.nle (search d.verifier ▹ Term.quoteTree g) BOT) ↔
      ∃ w, d.Accepts (Wire.bits (.node g w)) := by
  simp only [KernelQuote.search_iff i j,executable d i j]

end Tape.Controller

/-- A bit procedure on self-delimiting tree requests, with an unbounded binary tape. -/
def Executable (P : List Bool → Bool) : Prop :=
  ∃ n, ∃ d : Tape.Controller n, ∀ t, d.Accepts (Wire.bits t) ↔ P (Wire.bits t) = true

variable (sig : Signature) (env : Lean.Kernel.Environment) (fuel depth : USize)

theorem uniform (h : Executable (Wire.driver sig env fuel depth)) :
    ∃ f, Verifies program program (Accepted sig env fuel depth) f := by
  obtain ⟨n,d,k⟩ := h
  refine ⟨d.verifier,fun i j g w => ?_⟩
  exact (d.executable i j (program.put g) w).trans
    ((k (.node (program.put g) w)).trans (Wire.tree_iff sig env fuel depth g w))

theorem effective (h : Executable (Wire.driver sig env fuel depth)) :
    Effective program program (Accepted sig env fuel depth) :=
  (kernel_criterion ..).mpr (uniform sig env fuel depth h)

end Hstar.KernelRun
