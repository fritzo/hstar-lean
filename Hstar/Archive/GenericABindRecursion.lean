module

public import Hstar.GenericABind.Denote
import Hstar.GenericABind.AssignedLaws
import Hstar.GenericABind.FullAdequacy
import Hstar.SeededFixedPoint

/-! Contextual recursion laws for extended terms. Unconditional equations hold
with live names. Stabilization needs its premises at every atom assignment,
which name-free premises provide. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior Code)
open Observation.Behavior

/-- The least fixed point of an extended term. -/
def Expr.fix {n : Nat} (g : Expr n) : Expr n :=
  (Expr.code (.ofTerm .leastFixedPoint)).app g

/-- The corrected closure of an extended term at a seed. -/
def Expr.closureAt {n : Nat} (a x : Expr n) : Expr n :=
  ((Expr.code (.ofTerm .closure)).app a).app x

theorem Expr.denote_fix {n : Nat} (g : Expr n) (atoms : Atom → Behavior) (env : Fin n → Behavior) :
    g.fix.denote atoms env = fixed (g.denote atoms env) := by
  simp only [Expr.fix, Expr.denote_app, Expr.denote_code, ← Behavior.denote_eq]
  exact leastFixedPoint_apply _

theorem Expr.denote_closureAt {n : Nat} (a x : Expr n) (atoms : Atom → Behavior)
    (env : Fin n → Behavior) :
    (a.closureAt x).denote atoms env =
      Behavior.app (closure (a.denote atoms env)) (x.denote atoms env) := by
  simp only [Expr.closureAt, Expr.denote_app, Expr.denote_code, ← Behavior.denote_eq]
  rfl

/-- Unfolding is contextual, including at terms with live names. -/
theorem contextual_fix_unfold {n : Nat} (g : Expr n) :
    Less g.fix (g.app g.fix) ∧ Less (g.app g.fix) g.fix := by
  apply contextual_eq_of_denote assigned_dominance
  intro atoms env
  rw [Expr.denote_app, Expr.denote_fix]
  exact fixed_unfold _

theorem contextual_closure_unfold {n : Nat} (a x : Expr n) :
    Less (a.closureAt x) (x.join (a.app (a.closureAt x))) ∧
      Less (x.join (a.app (a.closureAt x))) (a.closureAt x) := by
  apply contextual_eq_of_denote assigned_dominance
  intro atoms env
  simp only [Expr.denote_join, Expr.denote_app, Expr.denote_closureAt]
  exact closure_unfold _ _

/-- The accumulated orbit step is contextual, including with live names. -/
theorem contextual_closure_expose_seed {n : Nat} (a x : Expr n) :
    Less (a.closureAt x) (x.join (a.closureAt (x.join (a.app x)))) ∧
      Less (x.join (a.closureAt (x.join (a.app x)))) (a.closureAt x) := by
  apply contextual_eq_of_denote assigned_dominance
  intro atoms env
  simp only [Expr.denote_join, Expr.denote_app, Expr.denote_closureAt]
  exact closure_expose_seed _ _

/-- Stabilization needs its premise at every atom assignment. -/
theorem contextual_closure_of_stable {n : Nat} (a x : Expr n)
    (h : ∀ atoms env, (x.join (a.app x)).denote atoms env = x.denote atoms env) :
    Less (a.closureAt x) x ∧ Less x (a.closureAt x) := by
  apply contextual_eq_of_denote assigned_dominance
  intro atoms env
  rw [Expr.denote_closureAt]
  apply closure_eq_of_step_stable
  simpa only [Expr.denote_join, Expr.denote_app] using h atoms env

/-- A seed below every output stabilizes the fixed point. -/
theorem contextual_fix_of_stable {n : Nat} (g s : Expr n)
    (hs : ∀ atoms env z, s.denote atoms env ≤ app (g.denote atoms env) z)
    (h : ∀ atoms env, app (g.denote atoms env) (s.denote atoms env) ≤ s.denote atoms env) :
    Less g.fix s ∧ Less s g.fix := by
  apply contextual_eq_of_denote assigned_dominance
  intro atoms env
  rw [Expr.denote_fix]
  exact (fixed_le (h atoms env)).antisymm (le_fixed_of_forall_le _ _ (hs atoms env))

/-- Exposing a seed and accumulating one round preserves the fixed point. -/
theorem contextual_fix_accumulate {n : Nat} (g g' s : Expr n)
    (hs : ∀ atoms env z, s.denote atoms env ≤ app (g.denote atoms env) z)
    (hg : ∀ atoms env z, app (g'.denote atoms env) z =
      (s.denote atoms env ⊔ app (g.denote atoms env) (s.denote atoms env)) ⊔
        app (g.denote atoms env) z) :
    Less g.fix (s.join g'.fix) ∧ Less (s.join g'.fix) g.fix := by
  apply contextual_eq_of_denote assigned_dominance
  intro atoms env
  rw [Expr.denote_join, Expr.denote_fix, Expr.denote_fix]
  have hbase := le_fixed_of_forall_le _ _ (hs atoms env)
  have hnext : s.denote atoms env ⊔ app (g.denote atoms env) (s.denote atoms env) ≤
      fixed (g.denote atoms env) :=
    sup_le hbase ((app_mono le_rfl hbase).trans_eq (fixed_unfold _).symm)
  rw [fixed_eq_of_seeded_step _ _ _ hnext (hg atoms env)]
  exact (sup_eq_right.mpr hbase).symm

/-- Recursion at a static argument moves inside that argument. -/
theorem contextual_fix_static {n : Nat} (c x : Expr n) :
    Less (((Expr.code .s).app c).fix.app x) (c.app x).fix ∧
      Less (c.app x).fix (((Expr.code .s).app c).fix.app x) := by
  apply contextual_eq_of_denote assigned_dominance
  intro atoms env
  simp only [Expr.denote_app, Expr.denote_fix, Expr.denote_code]
  exact fixed_static_argument (c.denote atoms env) (x.denote atoms env)

end Hstar.GenericABind
