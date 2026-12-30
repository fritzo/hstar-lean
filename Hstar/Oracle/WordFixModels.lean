module

public import Hstar.Oracle.WordFix
public import Hstar.Oracle.ChurchSearch
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Two countermodels using only precomposition and join
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace WordFix
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "J" => embed (Algebra.denote Term.j)
open Orbit (shift shift_at)

theorem strict_shift {s : Completion} (e : comp s s = s) : Strict (shift s) where
  zero := by
    apply ext_app
    intro x
    rw [shift_at,bot_apply,bot_apply]
  idem f := by
    apply ext_app
    intro x
    rw [shift_at,shift_at,← comp_apply s s,e,shift_at]

def lowMap := shift BOT
def highMap := shift TOP
def up := app J I
def lower := comp up lowMap

theorem low_at (f x : Completion) : app (app lowMap f) x = app f BOT := by
  rw [lowMap,shift_at,bot_apply]

theorem high_at (f x : Completion) : app (app highMap f) x = app f TOP := by
  rw [highMap,shift_at,top_apply]

theorem up_at (x : Completion) : app up x = I ⊔ x := j_apply ..

theorem low_up (x : Completion) : app lowMap (app up x) = app lowMap x := by
  apply ext_app
  intro y
  rw [low_at,up_at,sup_app,identity_apply,sup_eq_right.mpr (embed_bot_le _),low_at]

theorem low_idem : Strict lowMap := strict_shift (by
  apply ext_app
  intro x
  rw [comp_apply,bot_apply,bot_apply])

theorem high_idem : Strict highMap := strict_shift (by
  apply ext_app
  intro x
  rw [comp_apply,top_apply,top_apply])

theorem low_bound (x : Completion) : app lowMap x ≤ x := by
  apply le_of_app_le
  intro y
  rw [low_at]
  exact app_mono le_rfl (embed_bot_le _)

theorem high_bound (x : Completion) : x ≤ app highMap x := by
  apply le_of_app_le
  intro y
  rw [high_at]
  exact app_mono le_rfl (le_embed_top _)

theorem low_identity : app lowMap I = BOT := by
  apply ext_app
  intro x
  rw [low_at,identity_apply,bot_apply]

theorem high_identity : app highMap I = TOP := by
  apply ext_app
  intro x
  rw [high_at,identity_apply,top_apply]

theorem lower_fixed : app Y lower = I := by
  have e := iter_le lower 1
  rw [iter,lower,comp_apply,up_at] at e
  refine le_antisymm (Y_le ?_) (le_sup_left.trans e)
  rw [lower,comp_apply,up_at,low_identity,sup_eq_left.mpr (embed_bot_le _)]

theorem up_fixed : app Y up = I := by
  have e := iter_le up 1
  rw [iter,up_at] at e
  exact le_antisymm (Y_le (by rw [up_at,sup_idem])) (le_sup_left.trans e)

theorem extremal : ¬ Goal lowMap lower := by
  rw [Goal,lower_fixed,low_identity]
  exact fun e => Plotkin.idB_ne_bot (embedding.injective e.symm)

theorem inflation : ¬ Goal highMap up := by
  rw [Goal,up_fixed,high_identity]
  intro d
  have w := congrArg (fun p => app p BOT) d
  exact Behavior.bot_ne_top (embedding.injective
    ((identity_apply _).symm.trans (w.symm.trans (top_apply _))))

end WordFix

end Hstar.Observation.Completion
