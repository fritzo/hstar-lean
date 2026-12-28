module

public import Hstar.SystemF.Totality
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Comparing arbitrary completed programs at all finite Scott numerals -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion
open ClosedLambda
open PartrecCompiler (num)
open TestingLogic.Testable (natType)
open SystemF.Certificate (test)

local notation "K" => embed (Algebra.denote Term.k)
local notation "R" => embed (Algebra.denote Term.inr)
local notation "S" => embed (Algebra.denote Term.s)

def natGuard : Behavior := lam2 (cst test ⋆ v0 ⋆ (v1 ⋆ (cst natType ⋆ v0)))
local notation "G" => embed natGuard

theorem natGuard_apply (a : Completion) (x : Behavior) :
    app (app G a) (embed x) =
      app (embed (Reach.valid x)) (app a (embed (Reach.code x))) := by
  approximate_completion
  unfold natGuard
  beta
  have he : Algebra.app test x = Reach.valid x := Behavior.comp_apply _ _ _
  simp only [Fin.cases_zero, he]
  rfl

theorem natGuard_num (a : Completion) (n : Nat) :
    app (app G a) (embed (num n)) = app a (embed (num n)) := by
  rw [natGuard_apply, Reach.valid_num, Reach.code_num]
  exact identity_apply _

theorem natGuard_le {a b : Completion} :
    app G a ≤ app G b ↔ ∀ n, app a (embed (num n)) ≤ app b (embed (num n)) := by
  constructor
  · intro h n
    rw [← natGuard_num, ← natGuard_num b]
    exact app_mono h le_rfl
  intro h
  apply le_of_app_le
  intro x
  refine iSup_le fun u => iSup_le fun v => ?_
  refine (embed_app_le u.property (le_refl (embed v.val))).trans ?_
  refine le_trans ?_ (app_mono (le_refl (app G b)) v.property)
  rw [natGuard_apply, natGuard_apply]
  rcases Reach.cases_code v.val with hb | ⟨n, hi, hn⟩ | ht
  · rw [hb, bot_apply, bot_apply]
  · rw [hn]
    exact app_mono le_rfl (h n)
  rw [ht, top_apply, top_apply]

private theorem succ (n : Nat) : app R (embed (num n)) = embed (num (n + 1)) :=
  app_embed _ _

theorem natGuard_induct {a b s : Completion} (hz : app a K ≤ app b K)
    (ha : app G (comp a R) ≤ app G (app (app S s) a))
    (hb : app G (app (app S s) b) ≤ app G (comp b R)) : app G a ≤ app G b := by
  apply natGuard_le.mpr
  intro n
  induction n with
  | zero => exact hz
  | succ n ih =>
    have hl := natGuard_le.mp ha n
    have hr := natGuard_le.mp hb n
    rw [comp_apply, succ, subs_apply] at hl
    rw [comp_apply, succ, subs_apply] at hr
    exact hl.trans ((app_mono le_rfl ih).trans hr)

theorem natGuard_zero (a : Completion) : app (app G a) K = app a K :=
  natGuard_num a 0

theorem natGuard_shift (a : Completion) :
    app G (comp (app G a) R) = app G (comp a R) := by
  apply le_antisymm <;> apply natGuard_le.mpr <;> intro n <;>
    rw [comp_apply, comp_apply, succ, natGuard_num]

theorem natGuard_map {a b : Completion} (f : Completion) (h : app G a ≤ app G b) :
    app G (comp f a) ≤ app G (comp f b) := by
  apply natGuard_le.mpr
  intro n
  rw [comp_apply, comp_apply]
  exact app_mono le_rfl (natGuard_le.mp h n)

theorem natGuard_base {a b : Completion} (h : app G a ≤ app G b) : app a K ≤ app b K :=
  natGuard_le.mp h 0

theorem natGuard_next {a b : Completion} (h : app G a ≤ app G b) :
    app G (comp a R) ≤ app G (comp b R) := by
  rw [← natGuard_shift, ← natGuard_shift b]
  exact app_mono le_rfl (comp_mono h le_rfl)

theorem natGuard_step {a b : Completion} (s : Completion) (h : app G a ≤ app G b) :
    app G (app (app S s) a) ≤ app G (app (app S s) b) := by
  apply natGuard_le.mpr
  intro n
  rw [subs_apply, subs_apply]
  exact app_mono le_rfl (natGuard_le.mp h n)

end Hstar.Observation.Completion
