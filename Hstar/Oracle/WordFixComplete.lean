module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.WordFixModels
import Hstar.Oracle.WordFixEvaluate
import Hstar.Oracle.WordFixSound

/-! # Complete decision procedures for single composition premises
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

def Forces (a b : Word) :=
  ∀ p u : Completion, Strict p → a.run p u = b.run p u → Goal p u

def ForcesLe (a b : Word) :=
  ∀ p u : Completion, Strict p → a.run p u ≤ b.run p u → Goal p u

variable {a b : Word}

theorem rejected (d : ¬ a.test b) :
    a.run lowMap lower = b.run lowMap lower ∨ a.run highMap up = b.run highMap up := by
  cases a <;> cases b <;> try contradiction
  · exact Or.inl rfl
  · left
    rw [zero_left,zero_left]
  · right
    simp only [test,Bool.or_eq_true,not_or] at d
    rw [raised _ d.1,mixed (.step _) d.2]
  · right
    simp only [test,Bool.or_eq_true,not_or] at d
    rw [raised _ d.1,mixed (.step _) d.2]
  · left
    rw [top_left,top_left]

theorem rejected_le (d : ¬ a.testLe b) :
    a.run lowMap lower ≤ b.run lowMap lower ∨ a.run highMap up ≤ b.run highMap up := by
  cases a with
  | unit =>
    right
    apply le_of_app_le
    intro x
    rw [run,identity_apply]
    exact grows _ _
  | proj w =>
    left
    rw [zero_left]
    exact least _
  | step w =>
    cases b with
    | unit => contradiction
    | proj v =>
      right
      rw [raised v d]
      exact le_embed_top _
    | step =>
      left
      rw [top_left,top_left]

theorem exact (a b : Word) : Forces a b ↔ a.test b := by
  refine ⟨fun h => ?_,fun d _ _ e f => sound e d f⟩
  by_contra d
  rcases rejected d with k|k
  · exact extremal (h _ _ low_idem k)
  exact inflation (h _ _ high_idem k)

theorem exact_le (a b : Word) : ForcesLe a b ↔ a.testLe b := by
  refine ⟨fun h => ?_,fun d _ _ e f => sound_le e d f⟩
  by_contra d
  rcases rejected_le d with k|k
  · exact extremal (h _ _ low_idem k)
  exact inflation (h _ _ high_idem k)

theorem le_weak (d : ForcesLe a b) {p u : Completion} (h : Strict p)
    (e : a.run p u ≤ b.run p u) : app u BOT = BOT := by
  have w := (exact_le _ _).mp d
  have z : app (b.run p u) BOT = BOT := by
    apply pure_at _ _ h.zero
    cases a <;> cases b <;> first | contradiction | exact w
  apply le_antisymm _ (embed_bot_le _)
  have t := (app_mono e (le_refl BOT)).trans_eq z
  cases a with
  | unit | proj => cases b <;> contradiction
  | step a =>
    rw [run,comp_apply] at t
    exact (app_mono le_rfl (embed_bot_le _)).trans t

theorem shift_iff (a b : Word) :
    (∀ s u, comp s s = s → a.run (Orbit.shift s) u = b.run (Orbit.shift s) u →
      comp (app Y u) s = app Y u) ↔ a.test b := by
  have e (s u) : comp (app Y u) s = app Y u ↔ Goal (Orbit.shift s) u := by
    rw [Goal,Orbit.shift,tran_apply]
    rfl
  simp only [e]
  refine ⟨fun h => ?_,fun d _ _ t f => sound (strict_shift t) d f⟩
  by_contra d
  rcases rejected d with k|k
  · exact extremal (h BOT lower (by
      apply ext_app
      intro x
      rw [comp_apply,bot_apply,bot_apply]) k)
  exact inflation (h TOP up (by
    apply ext_app
    intro x
    rw [comp_apply,top_apply,top_apply]) k)

end Word

end WordFix

end Hstar.Observation.Completion
