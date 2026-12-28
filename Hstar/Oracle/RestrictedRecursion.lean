module

public import Hstar.ClosedLambda
import Hstar.Oracle.CompletedLimits
import Mathlib.Order.CompleteLattice.Basic
public import Hstar.Oracle.CompletedApplication
import Hstar.Oracle.CompletedOrder

/-! # Restricted recursion on completed values

A call can affect the answer only if both the step and the call context
distinguish the two endpoints. Accessibility of this dependency relation
suffices for comparison at a single argument.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.Restricted
open ClosedLambda

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)

/-- Supply the step at x with the table y ↦ r y x (f y). -/
def calls : Behavior := lam4 (v3 ⋆ v0 ⋆ v1 ⋆ (v2 ⋆ v0))

def step : Behavior :=
  lam4 (v2 ⋆ v0 ⋆ (cst calls ⋆ v3 ⋆ v1 ⋆ v0))

def table (r f x : Completion) := app (app (app (embed calls) r) f) x

def op (r s : Completion) := app (app (embed step) r) s

def fix (r s : Completion) := app Y (op r s)

theorem table_apply (r f x y : Completion) :
    app (table r f x) y = app (app (app r y) x) (app f y) := by
  unfold table
  approximate_completion
  unfold calls
  beta

theorem op_apply (r s f x : Completion) :
    app (app (op r s) f) x = app (app s x) (table r f x) := by
  unfold op table
  approximate_completion
  unfold step
  beta

theorem unfold_fix (r s : Completion) : fix r s = app (op r s) (fix r s) := by
  unfold fix
  generalize op r s = f
  approximate_completion
  simp only [Behavior.leastFixedPoint_apply]
  exact Behavior.fixed_unfold _

/-- A context is sensitive if some change of its input can affect the result. -/
def Sensitive (c : Completion) : Prop := app c BOT ≠ app c TOP

theorem compare_context {c a b : Completion} (h : Sensitive c → a ≤ b) :
    app c a ≤ app c b := by
  by_cases hc : Sensitive c
  · exact app_mono le_rfl (h hc)
  have he : app c BOT = app c TOP := Classical.byContradiction hc
  exact (app_mono le_rfl (le_embed_top a)).trans
    (he.ge.trans (app_mono le_rfl (embed_bot_le b)))

theorem pure_ext {a b : Completion}
    (h : ∀ x : Behavior, app a (embed x) ≤ app b (embed x)) : a ≤ b := by
  apply le_of_app_le
  intro x
  refine iSup_le fun u => iSup_le fun v => ?_
  exact (embed_app_le u.property (le_refl (embed v.val))).trans
    ((h v.val).trans (app_mono le_rfl v.property))

/-- Potential dependencies, allowing arbitrary untyped call contexts. -/
def Edge (r s : Completion) (y x : Behavior) : Prop :=
  Sensitive (app s (embed x)) ∧ Sensitive (app (app r (embed y)) (embed x))

theorem local_mono {r s a b : Completion} {x : Behavior}
    (h : ∀ y, Edge r s y x → app a (embed y) ≤ app b (embed y)) :
    app (app (op r s) a) (embed x) ≤ app (app (op r s) b) (embed x) := by
  rw [op_apply, op_apply]
  apply compare_context
  intro hs
  apply pure_ext
  intro y
  rw [table_apply, table_apply]
  exact compare_context fun hr => h y ⟨hs, hr⟩

theorem fix_le {r s b : Completion} (h : app (op r s) b ≤ b) : fix r s ≤ b :=
  Y_le h

theorem le_fix_at {r s a : Completion} {x : Behavior} (hx : Acc (Edge r s) x)
    (h : a ≤ app (op r s) a) : app a (embed x) ≤ app (fix r s) (embed x) := by
  induction hx with
  | intro x _ ih =>
    exact (app_mono h le_rfl).trans ((local_mono ih).trans_eq
      (congrArg (fun f => app f (embed x)) (unfold_fix r s).symm))

theorem le_fix {r s a : Completion} (hw : WellFounded (Edge r s))
    (h : a ≤ app (op r s) a) : a ≤ fix r s :=
  pure_ext fun x => le_fix_at (hw.apply x) h

theorem unique {r s a : Completion} (hw : WellFounded (Edge r s))
    (h : a = app (op r s) a) : a = fix r s :=
  le_antisymm (le_fix hw h.le) (fix_le h.ge)

end Hstar.Observation.Completion.Restricted
