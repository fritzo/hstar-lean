module

public import Hstar.Diffusion.Quadratic.Evolution
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Homomorphisms commute with quadratic evolution
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X Y : Type}

variable (G : Grammar A B) {M : Algebra A B X} {N : Algebra A B Y} (q : Hom M N)

theorem map_reset : (reset G M).map q.toFun = reset G N := by
  apply Law.ext
  funext f
  change G.generators.expect (fun a => f (q.toFun (M.gen a))) = _
  simp only [q.gen]
  rfl

theorem map_convolve (u v : Law X) :
    (convolve G M u v).map q.toFun =
      convolve G N (u.map q.toFun) (v.map q.toFun) := by
  apply Law.ext
  funext f
  change G.operations.expect (fun b => u.expect fun x => v.expect fun y =>
    f (q.toFun (M.op b x y))) = _
  simp only [q.op]
  rfl

theorem map_step (u : Law X) :
    (step G M u).map q.toFun = step G N (u.map q.toFun) := by
  unfold step
  rw [← map_reset G q, ← map_convolve G q]
  rfl

theorem map_evolve (n : ℕ) :
    (evolve G M n).map q.toFun = evolve G N n := by
  induction n with
  | zero => exact map_reset G q
  | succ n ih => rw [evolve, map_step, ih, evolve]

end Hstar.Diffusion.Quadratic
