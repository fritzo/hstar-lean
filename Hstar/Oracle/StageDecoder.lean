module

public import Hstar.Oracle.StageData
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Decoding the finite stages on their carrier, and a global obstruction
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Insertion
local notation "K" => embed (Algebra.denote Term.k)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

open Generation Shallow DataPrograms DataTerms
local notation "R" => embed (Algebra.denote Term.inr)

variable (T : DataPrograms ℕ) (s : Completion)

def decode :=
  comp (app box K) (app T.test (T.point 0)) ⊔
    comp (app (guard T.enum) R) (comp (Orbit.shift s) T.test)

theorem decode_at (x : Completion) :
    app (decode T s) x =
      app (app (app T.test (T.point 0)) x) K ⊔
      ⨆ n, app (app (app T.test x) (app s (T.point n))) (app R (T.point n)) := by
  rw [decode,sup_app,comp_apply,box_at,comp_apply,comp_apply,guard_apply,T.enumerate]
  simp only [subs_apply,Orbit.shift_at]

variable {T s}

theorem decode_zero (h : ∀ n, app s (T.point n) = T.point (n + 1)) :
    app (decode T s) (T.point 0) = K := by
  rw [decode_at,T.same,identity_apply,sup_eq_left]
  apply iSup_le
  intro n
  rw [h,T.diff _ _ (Nat.zero_ne_add_one n),bot_apply]
  exact embed_bot_le _

theorem decode_succ (h : ∀ n, app s (T.point n) = T.point (n + 1)) (n : ℕ) :
    app (decode T s) (app s (T.point n)) = app R (T.point n) := by
  rw [h,decode_at,T.diff _ _ (Nat.zero_ne_add_one n),bot_apply,
    sup_eq_right.mpr (embed_bot_le _)]
  refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le n ?_)
  · rw [h]
    by_cases e : n = j
    · rw [e,T.same,identity_apply]
    rw [T.diff _ _ (Nat.succ_ne_succ_iff.mpr e),bot_apply]
    exact embed_bot_le _
  rw [h,T.same,identity_apply]

variable {α : Type} (A : DataPrograms α) (i : α)

theorem stage_decoder :
    let k := decode (stages A i) (powerObject A)
    app k (start A i) = K ∧
      ∀ n, app k (app (powerObject A) ((stages A i).point n)) =
        app R ((stages A i).point n) := by
  rw [start,present_at]
  exact ⟨decode_zero (successor A i),decode_succ (successor A i)⟩

theorem no_global_split {s k z : Completion} (t : app s TOP = TOP) : ¬ Splits z s k := by
  intro h
  have e : app k TOP = app R TOP := by
    conv_lhs => rw [← t,← comp_apply,h.next]
  have le : K ≤ app R TOP := h.seed.ge.trans ((app_mono le_rfl (le_embed_top _)).trans_eq e)
  have b := app_mono (app_mono le (le_refl TOP)) (le_refl BOT)
  have r : app (app (app R TOP) TOP) BOT = BOT := by
    have u (a b c : Completion) : app (app (app R a) b) c = app c a := by
      approximate_completion
      exact Behavior.inr_apply _ _ _
    rw [u,bot_apply]
  rw [k_apply,r] at b
  exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) b))

theorem no_power_split (k : Completion) : ¬ Splits (start A i) (powerObject A) k :=
  no_global_split (by rw [powerObject,box_at,top_apply])

local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def decodeTerm (d : DataTerms) (z u : Term) :=
  let left := (Term.c ▹ Term.identity ▹ Term.k) ◆ (d.test ▹ z)
  let right := (selectorTerm ▹ d.enum ▹ Term.inr) ◆ shift u ◆ d.test
  Term.j ▹ left ▹ right

theorem value_decode {d : DataTerms} {z u : Term} (h : d.Spells T) (k : value z = T.point 0)
    (e : value u = s) : value (decodeTerm d z u) = decode T s := by
  simp only [decodeTerm,shift,value_app,value_comp,h.enum,h.test,k,e]
  exact j_apply _ _

end Hstar.Observation.Completion.Insertion
