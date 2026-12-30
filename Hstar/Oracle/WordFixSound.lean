module

public import Hstar.Oracle.WordFix
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Derivations for composition equations and inequalities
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

variable {p u : Completion} {a b : Word}

theorem low (h : Strict p) (d : b.pure) (e : (step a).run p u ≤ b.run p u) :
    Goal p u := by
  apply strict_goal h
  have w := app_mono e (le_refl BOT)
  rw [run,comp_apply,pure_at b d h.zero] at w
  exact (app_mono le_rfl (embed_bot_le _)).trans w

theorem range (h : Strict p) (e : (proj a).run p u = I) : Goal p u := by
  have k (x : Completion) : app p (app (a.run p u) x) = x := by
    rw [← comp_apply,← show (proj a).run p u = comp p (a.run p u) from rfl,e,identity_apply]
  have j := h.idem (app (a.run p u) (app Y u))
  rwa [k,← Goal] at j

theorem cross (h : Strict p) (d : a.pure || b.ordered)
    (e : (proj a).run p u = (step b).run p u) : Goal p u := by
  rcases Bool.or_eq_true_iff.mp d with v|v
  · exact low h (b := .proj a) v e.ge
  apply advance h v
  intro x
  have w := congrArg (fun z => app z x) e
  change app (comp _ _) _ = app (comp _ _) _ at w
  rw [comp_apply,comp_apply] at w
  rw [← w,h.idem]

theorem sound (h : Strict p) (d : a.test b) (e : a.run p u = b.run p u) : Goal p u := by
  cases a <;> cases b <;> try contradiction
  · exact range h e.symm
  · exact low h (b := .unit) rfl e.ge
  · exact range h e
  · exact cross h d e
  · exact low h (b := .unit) rfl e.le
  · exact cross h d e.symm

theorem sound_le (h : Strict p) (d : a.testLe b) (e : a.run p u ≤ b.run p u) : Goal p u := by
  cases a <;> cases b <;> try contradiction
  · exact low h (b := .unit) rfl e
  · exact low h (b := .proj _) d e

end Word

end WordFix

end Hstar.Observation.Completion
