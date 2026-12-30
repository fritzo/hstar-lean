module

public import Hstar.Oracle.GeneratedSemantics
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.OrbitSplit
import Hstar.Oracle.OrbitData

/-! # Numerical term evaluation for a decoder restricted to data
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Shallow.OrbitSplit
open Basis Generation Power Splits
local notation "I" => embed (Algebra.denote Hstar.Term.identity)
local notation "K" => embed (Algebra.denote Hstar.Term.k)

variable {z s k : Completion}
local notation "L" => Enumerated.language z s (fold k)
local notation "valAt" => run z s


theorem add_at (h : OrbitSplit z s k) (m n : ℕ) :
    app (app (L).add (valAt m)) (valAt n) = valAt (m + n) := by
  change app (app (concrete.foldWith (fold k) I (comp K s)) (valAt m)) (valAt n) = _
  induction n with
  | zero => rw [run, h.foldSeed, identity_apply, Nat.add_zero]
  | succ n ih => rw [run, h.foldNext, comp_apply, k_apply, ih, Nat.add_succ, run]

theorem mul_at (h : OrbitSplit z s k) (m n : ℕ) :
    app (app (L).mul (valAt m)) (valAt n) = valAt (m * n) := by
  change app (app (concrete.foldWith (fold k) (app K z) (L).add) (valAt m)) (valAt n) = _
  induction n with
  | zero => rw [run, h.foldSeed, k_apply, Nat.mul_zero, run]
  | succ n ih => rw [run, h.foldNext, ih, h.add_at, Nat.mul_succ]


variable {Γ : Ctx} {e : Completion} {ρ : Env Γ}

theorem eval_by (h : OrbitSplit z s k) (he : ∀ i : Var Γ .num, app (proj L i) e = valAt (ρ i)) :
    (t : Power.Term Γ .num) → app (transNum L t) e = valAt (Power.eval ρ t)
  | .var i => by simp only [transNum, Power.eval]; exact he i
  | .zero => by simp only [transNum, Power.eval]; exact k_apply z e
  | .succ a => by
    simp only [transNum, Power.eval]
    change app (comp s (transNum L a)) e = _
    rw [comp_apply, h.eval_by he a]
    rfl
  | .add a b => by
    simp only [transNum, Power.eval]
    change app (concrete.bin (L).add (transNum L a) (transNum L b)) e = _
    rw [bin_at, h.eval_by he a, h.eval_by he b, h.add_at]
    rfl
  | .mul a b => by
    simp only [transNum, Power.eval]
    change app (concrete.bin (L).mul (transNum L a) (transNum L b)) e = _
    rw [bin_at, h.eval_by he a, h.eval_by he b, h.mul_at]
    rfl


theorem eval_term (h : OrbitSplit z s k) (he : Matches z s k e ρ) :
    (t : Power.Term Γ .num) → app (transNum L t) e = valAt (Power.eval ρ t) :=
  fun x => h.eval_by (ρ := ρ) he.numbers x

end Hstar.Observation.Completion.Shallow.OrbitSplit
