module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.UniqueFix
public import Hstar.Oracle.ChurchSearch
public import Hstar.Oracle.WordFix

/-! # Inserting an invariant into its own recursion
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace WordFix
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "J" => embed (Algebra.denote Term.j)
variable {p u s : Completion}

theorem preserve (z : app p BOT = BOT) (h : comp p (comp u p) = comp u p) : Goal p u := by
  apply Word.cofinal
  intro n
  refine ⟨n,le_rfl,?_⟩
  induction n with
  | zero => exact z
  | succ n ih =>
    have d := congrArg (fun q => app q (iter u n)) h
    change app (comp _ _) _ = app (comp _ _) _ at d
    rwa [comp_apply,comp_apply,ih] at d

theorem insert (z : app p BOT = BOT) (h : comp p (comp u p) = comp u p) :
    app Y (comp u p) = app Y u := by
  have a : app p (app Y u) = app Y u := preserve z h
  have b : app p (app Y (comp u p)) = app Y (comp u p) := by
    have d := congrArg (fun q => app q (app Y (comp u p))) h
    change app (comp p _) _ = app (comp u p) _ at d
    rwa [comp_apply,← UniqueFix.unfold] at d
  apply le_antisymm
  · apply Y_le
    rw [comp_apply,a,← UniqueFix.unfold]
  apply Y_le
  have e := UniqueFix.unfold (comp u p)
  rw [comp_apply,b] at e
  exact e.ge

theorem precompose (h : comp (Orbit.shift s) (comp u (Orbit.shift s)) = comp u (Orbit.shift s)) :
    comp (app Y u) s = app Y u ∧ app Y (comp u (Orbit.shift s)) = app Y u := by
  have z : app (Orbit.shift s) BOT = BOT := by
    apply ext_app
    intro x
    rw [Orbit.shift_at,bot_apply,bot_apply]
  refine ⟨?_,insert z h⟩
  have e := preserve z h
  rw [Goal,Orbit.shift,tran_apply] at e
  exact e

end WordFix

end Hstar.Observation.Completion
