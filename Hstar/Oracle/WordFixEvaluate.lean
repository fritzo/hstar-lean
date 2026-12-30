module

public import Hstar.Oracle.WordFixModels
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Evaluation of arbitrary words on the two countermodels
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace WordFix
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "J" => embed (Algebra.denote Term.j)
namespace Word

theorem projected (w : Word) (x : Completion) :
    app lowMap (app (w.run lowMap lower) x) = app lowMap x := by
  induction w with
  | unit => rw [run,identity_apply]
  | proj w ih => rw [run,comp_apply,low_idem.idem,ih]
  | step w ih => rw [run,comp_apply,lower,comp_apply,low_up,low_idem.idem]; exact ih

theorem zero_left (w : Word) : (proj w).run lowMap lower = lowMap := by
  apply ext_app
  intro x
  rw [run,comp_apply,projected]

theorem top_left (w : Word) : (step w).run lowMap lower = lower := by
  apply ext_app
  intro x
  rw [run,comp_apply]
  change app (comp up lowMap) _ = app (comp up lowMap) _
  rw [comp_apply,projected,comp_apply]

theorem least (w : Word) : lowMap ≤ w.run lowMap lower := by
  cases w with
  | unit =>
    apply le_of_app_le
    intro x
    rw [run,identity_apply]
    exact low_bound x
  | proj w => exact (zero_left w).ge
  | step w =>
    rw [top_left]
    apply le_of_app_le
    intro x
    rw [lower,comp_apply,up_at]
    exact le_sup_right

theorem grows (w : Word) (x : Completion) : x ≤ app (w.run highMap up) x := by
  induction w with
  | unit => exact (identity_apply _).ge
  | proj w ih =>
    rw [run,comp_apply]
    exact ih.trans (high_bound _)
  | step w ih =>
    rw [run,comp_apply,up_at]
    exact ih.trans le_sup_right

theorem raised (w : Word) (d : ¬ w.pure) : (proj w).run highMap up = TOP := by
  apply ext_app
  intro x
  rw [run,comp_apply,top_apply]
  have h : I ≤ app (w.run highMap up) x := by
    induction w with
    | unit => exact (d rfl).elim
    | proj w ih =>
      rw [run,comp_apply]
      exact (ih d).trans (high_bound _)
    | step w =>
      rw [run,comp_apply,up_at]
      exact le_sup_left
  exact le_antisymm (le_embed_top _) (high_identity.ge.trans (app_mono le_rfl h))

theorem mixed (w : Word) (d : ¬ w.ordered) : w.run highMap up = TOP := by
  induction w with
  | unit => exact (d rfl).elim
  | proj w => exact raised w d
  | step w ih =>
    apply ext_app
    intro x
    rw [run,comp_apply,ih d,top_apply,up_at,sup_eq_right.mpr (le_embed_top _)]

end Word

end WordFix

end Hstar.Observation.Completion
