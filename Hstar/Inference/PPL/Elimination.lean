module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Elimination for nested finite sums and ratios

A factorization at a sum node records that the first factor depends only
on the first index. Evaluation enumerates pairs. Compilation eliminates
the second index before multiplying by the first factor. Division nodes
are barriers, so normalization stays inside its original scope.
-/

@[expose] public section

namespace Hstar.Inference.PPL

open Filter Topology

/-- A scalar query with shared input coordinates and explicit finite scopes. -/
inductive Query (I : Type*) where
  | const (x : ℝ)
  | input (i : I)
  | ratio (a b : Query I)
  | marginal {m n : ℕ} (a : Fin m → Query I) (b : Fin m → Fin n → Query I)

namespace Query

variable {I : Type*}

/-- Exhaustive semantics, with Lean's total division. -/
noncomputable def eval (x : I → ℝ) : Query I → ℝ
  | const c => c
  | input i => x i
  | ratio a b => eval x a / eval x b
  | marginal a b => ∑ i, ∑ j, eval x (a i) * eval x (b i j)

/-- Compile to a function of the input table using distributivity. -/
noncomputable def compile : Query I → (I → ℝ) → ℝ
  | const c => fun _ => c
  | input i => fun x => x i
  | ratio a b => fun x => compile a x / compile b x
  | marginal a b => fun x => ∑ i, compile (a i) x * ∑ j, compile (b i j) x

/-- Every denominator, including those in subqueries, is nonzero. -/
def Regular (x : I → ℝ) : Query I → Prop
  | const _ | input _ => True
  | ratio a b => Regular x a ∧ Regular x b ∧ eval x b ≠ 0
  | marginal a b => (∀ i, Regular x (a i)) ∧ ∀ i j, Regular x (b i j)

/-- Elimination preserves nested ratios pointwise, even on singular inputs. -/
theorem compile_eq (q : Query I) (x : I → ℝ) : q.compile x = eval x q := by
  induction q with
  | const | input => rfl
  | ratio a b ha hb => simp only [compile, eval, ha, hb]
  | marginal a b ha hb => simp only [compile, eval, ha, hb, Finset.mul_sum]

/-- Shared coordinate estimates may converge at different rates. -/
theorem consistent (q : Query I) {x : I → ℝ} (h : Regular x q)
    {X : ℕ → I → ℝ} (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => q.compile (X n)) atTop (𝓝 (eval x q)) := by
  simp only [compile_eq]
  induction q with
  | const => exact tendsto_const_nhds
  | input i => exact tendsto_pi_nhds.mp hx i
  | ratio a b ha hb =>
    rw [Regular] at h
    exact (ha h.1).div (hb h.2.1) h.2.2
  | marginal a b ha hb =>
    rw [Regular] at h
    simp only [eval]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (ha i (h.1 i)).mul (hb i j (h.2 i j))

end Query
end Hstar.Inference.PPL
