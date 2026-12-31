module

public import Hstar.KernelQuote.Minimum

/-! # A finite corpus compiler for both sides of host kernel acceptance -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom

namespace Table
variable {n m : Nat}

def compiler (A : Fin n → Bits m) : Classifier :=
  train A (compact A) (compact fun y x => A x y)

def literal (A : Fin n → Bits m) (x : Fin n) := code (compact A x)

theorem compiler_spec {s : Bundle} (i : basis ⊆ s) (j : Certified s) (A : Fin n → Bits m)
    (x : Fin n) (y : Fin m) :
    Proves s ((compiler A).ask (literal A x) (literal (fun b a => A a b) y)) ↔
      A x y = true :=
  (trained _ _ _ i j).mpr (compact_faithful A) x y

theorem literal_equal {s : Bundle} (j : Certified s) (A : Fin n → Bits m) (x y : Fin n) :
    Proves s (.eq (literal A x) (literal A y)) ↔ A x = A y := by
  rw [literal,literal,proved _ _ j]
  exact ⟨(minimum_spec A).1 x y,fun e => funext fun k => congrFun e _⟩

variable (env : Lean.Kernel.Environment) (fuel depth : USize)
    (proofs : Fin n → Lean.Expr) (goals : Fin m → Lean.ConstantVal)

/-- Both arguments to the signed comparison have lost their entire original syntax. -/
theorem finite_kernel {s : Bundle} (i : basis ⊆ s) (j : Certified s) :
    let A := acceptMatrix env fuel depth proofs goals
    ∀ x y, Proves s ((compiler A).ask (literal A x) (literal (fun b a => A a b) y)) ↔
      accepts env fuel depth (goals y) (proofs x) = true :=
  compiler_spec i j _

end Table

end Hstar.KernelQuote
