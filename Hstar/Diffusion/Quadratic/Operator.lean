module

public import Hstar.Diffusion.Quadratic.Algebra
public import Hstar.Diffusion.Quadratic.Law
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Quadratic stochastic evolution with resetting
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X Y : Type}

/-- Conditional generator and operation laws, and probability of composition. -/
structure Grammar (A B : Type) where
  generators : Law A
  operations : Law B
  p : ℝ
  valid : p ∈ Set.Icc (0 : ℝ) 1

variable (G : Grammar A B) (M : Algebra A B X)

/-- Compose two independent samples in the indicated order. -/
def convolve (u v : Law X) : Law X :=
  G.operations.bind fun b => u.bind fun x => v.map (M.op b x)

def reset : Law X := G.generators.map M.gen

def step (u : Law X) : Law X :=
  Law.mix G.p G.valid (reset G M) (convolve G M u u)

theorem expect_step (u : Law X) (f : X → ℝ) :
    (step G M u).expect f =
      (1 - G.p) * G.generators.expect (fun a => f (M.gen a)) +
      G.p * G.operations.expect (fun b => u.expect fun x => u.expect fun y =>
        f (M.op b x y)) := rfl

end Hstar.Diffusion.Quadratic
