module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.SamplingHull
public import Hstar.Oracle.SamplingOutput
import Hstar.Oracle.SamplingAxes

/-! # Linear pairing of programs below identity
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)
local notation "K" => embed (Algebra.denote Term.k)
namespace MaskStream
open Generation DataTerms Samples.Deflation
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "W" => embed (Algebra.denote Term.w)

def arrow (a : Term) := shift (shift a) ◆ Term.b
def putL := arrow .identity ◆ arrow .bottom
def putR := arrow .bottom ◆ arrow .identity
def readL := Term.w ◆ (Term.c ▹ Term.identity ▹ Term.k)
def readR := Term.w ◆ (Term.c ▹ Term.identity ▹ (Term.k ▹ Term.identity))
def output := (Term.c ▹ Term.s ▹ Term.identity) ◆ shift Term.k
def check := output ◆ hullTerm

theorem output_at (p : Completion) : app (value output) p = out p := by
  apply ext_app
  intro x
  simp only [output,value_comp,value_app,comp_apply]
  change app (app (app (app C S) I) (app (value (shift .k)) p)) x = _
  rw [tran_apply,subs_apply,identity_apply,out_at]
  simp only [shift,value_app]
  rw [show app (app (value Term.c) (value Term.b)) (value Term.k) = Orbit.shift K from rfl,
    Orbit.shift_at]

theorem check_pos {p : Completion} (d : p ≤ I) (e : p ≠ BOT) : app (value check) p = I := by
  rw [check,value_comp,comp_apply,output_at,hull_exact,out_hull d e]

theorem check_neg : app (value check) BOT = BOT := by
  rw [check,value_comp,comp_apply,output_at,hull_exact,hull_bot,out_bot]

theorem check_bit {p : Completion} (d : p ≤ I) :
    app (value check) p = BOT ∨ app (value check) p = I := by
  by_cases h : p = BOT
  · exact .inl (h.symm ▸ check_neg)
  exact .inr (check_pos d h)

theorem arrow_at (a : Term) (p f x : Completion) :
    app (app (app (value (arrow a)) p) f) x = app p (app f (app (value a) x)) := by
  simp only [arrow,value_comp,comp_apply,shift,value_app]
  change app (app (app (Orbit.shift (Orbit.shift (value a))) _) f) x = _
  rw [Orbit.shift_at]
  change app (comp p _) x = _
  rw [comp_apply,Orbit.shift_at]

theorem putL_at (p f x y : Completion) :
    app (app (app (app (value putL) p) f) x) y = app p (app (app f x) BOT) := by
  rw [putL,value_comp,comp_apply,arrow_at,arrow_at,value_bot,bot_apply,
    show value .identity = I from rfl,identity_apply]

theorem putR_at (p f x y : Completion) :
    app (app (app (app (value putR) p) f) x) y = app p (app (app f BOT) y) := by
  rw [putR,value_comp,comp_apply,arrow_at,arrow_at,value_bot,bot_apply,
    show value .identity = I from rfl,identity_apply]

theorem readL_at (p x : Completion) :
    app (app (value readL) p) x = app (app (app p K) x) x := by
  simp only [readL,value_comp,value_app,comp_apply]
  change app (app W (app (app box K) p)) x = _
  rw [box_at,copy_apply]

theorem readR_at (p x : Completion) :
    app (app (value readR) p) x = app (app (app p (app K I)) x) x := by
  simp only [readR,value_comp,value_app,comp_apply]
  change app (app W (app (app box (app K I)) p)) x = _
  rw [box_at,copy_apply]

variable {p : Completion}

theorem strict (d : p ≤ I) : app p BOT = BOT :=
  le_antisymm ((app_mono d le_rfl).trans_eq (identity_apply _)) (embed_bot_le _)

theorem left_le (d : p ≤ I) : app (value putL) p ≤ I := by
  apply le_of_app_le
  intro f
  rw [identity_apply]
  apply le_of_app_le
  intro x
  apply le_of_app_le
  intro y
  rw [putL_at]
  exact ((app_mono d le_rfl).trans_eq (identity_apply _)).trans (app_mono le_rfl (embed_bot_le _))

theorem right_le (d : p ≤ I) : app (value putR) p ≤ I := by
  apply le_of_app_le
  intro f
  rw [identity_apply]
  apply le_of_app_le
  intro x
  apply le_of_app_le
  intro y
  rw [putR_at]
  exact ((app_mono d le_rfl).trans_eq (identity_apply _)).trans
    (app_mono (app_mono le_rfl (embed_bot_le _)) le_rfl)

theorem head_le (d : p ≤ I) : app (value readL) p ≤ I := by
  apply le_of_app_le
  intro x
  rw [readL_at,identity_apply]
  have h := app_mono (app_mono (app_mono d (le_refl K)) (le_refl x)) (le_refl x)
  rwa [identity_apply,k_apply] at h

theorem tail_le (d : p ≤ I) : app (value readR) p ≤ I := by
  apply le_of_app_le
  intro x
  rw [readR_at,identity_apply]
  have h := app_mono (app_mono (app_mono d (le_refl (app K I))) (le_refl x)) (le_refl x)
  rwa [identity_apply,k_apply,identity_apply] at h

theorem left (p : Completion) : app (value readL) (app (value putL) p) = p := by
  apply ext_app
  intro x
  rw [readL_at,putL_at,k_apply]

theorem right (p : Completion) : app (value readR) (app (value putR) p) = p := by
  apply ext_app
  intro x
  rw [readR_at,putR_at,k_apply,identity_apply]

theorem left_other (d : p ≤ I) : app (value readL) (app (value putR) p) = BOT := by
  apply ext_app
  intro x
  rw [readL_at,putR_at,k_apply,strict d,bot_apply]

theorem right_other (d : p ≤ I) : app (value readR) (app (value putL) p) = BOT := by
  apply ext_app
  intro x
  rw [readR_at,putL_at,k_apply,identity_apply,strict d,bot_apply]

end MaskStream

end Hstar.Observation.Completion
