module

public import Hstar.GuardedExport
public import Hstar.Oracle.Subtest
import Hstar.Pair.JoinObstruction

/-! # Quantified assertions from the guarded export core

A total Boolean expression becomes the consequent of a quoted subtest
query. The guard identifies the quantified values; another Boolean
expression can further restrict them. The checked verdicts correspond to
the source assertion and to the existence of a source counterexample.
-/

@[expose] public noncomputable section

namespace Hstar.GuardedExport

open Observation Observation.Behavior TestingLogic JointOracle

local notation "I" => (Algebra.denote Term.identity : Behavior)

def forallOracle {a : Ty} (q : Expr a .bool) : OTerm :=
  subtestOracle (quoted a.guard) (quoted q.premise)

def implicationOracle {a : Ty} (p q : Expr a .bool) : OTerm :=
  subtestOracle (quoted p.premise) (quoted q.premise)

open Classical in
private theorem meaning_subtest_of_domain {a : Ty} (q : Expr a .bool) {s : Behavior}
    (hs : IsTest s) (P : a.Value → Prop)
    (hd : ∀ x, Passes s x → Passes a.guard x ∧ ∃ v, app a.testable.cast x = a.encode v ∧ P v)
    (he : ∀ v, P v → Passes s (a.encode v)) :
    meaning (subtestOracle (quoted s) (quoted q.premise)) =
      Completion.embed (if ∀ v, P v → q.eval v = true then I else ⊥) := by
  have he' : ¬ SubtestError s q.premise := by
    rintro ⟨x, hx, herr⟩
    obtain ⟨hg, v, hv, _⟩ := hd x hx
    rw [q.premise_apply_of_pass hg hv] at herr
    split_ifs at herr
    · exact Verdict.identity_ne_top herr
    · exact Behavior.bot_ne_top herr
  have hf : SubtestFailure s q.premise ↔ ∃ v, P v ∧ q.eval v = false := by
    constructor
    · rintro ⟨x, hx, hfail⟩
      obtain ⟨hg, v, hv, hp⟩ := hd x hx
      rw [q.premise_apply_of_pass hg hv] at hfail
      refine ⟨v, hp, ?_⟩
      cases hq : q.eval v
      · rfl
      · rw [hq, ite_eq_left rfl] at hfail
        exact (identity_ne_bot hfail).elim
    · rintro ⟨v, hp, hq⟩
      refine ⟨a.encode v, he v hp, ?_⟩
      rw [q.premise_apply_of_pass (a.pass_guard_encode v) (a.testable.total_encode v).1, hq,
        ite_eq_right Bool.false_ne_true]
  rw [meaning_subtestOracle hs q.isTest_premise, ite_eq_right he', hf]
  by_cases h : ∀ v, P v → q.eval v = true
  · have hneg : ¬ ∃ v, P v ∧ q.eval v = false := by
      rintro ⟨v, hp, hq⟩
      have hc := h v hp
      rw [hq] at hc
      exact Bool.false_ne_true hc
    rw [ite_eq_right hneg, ite_eq_left h]
  · have hex : ∃ v, P v ∧ q.eval v = false := by
      push Not at h
      obtain ⟨v, hp, hq⟩ := h
      exact ⟨v, hp, Bool.eq_false_of_not_eq_true hq⟩
    rw [ite_eq_left hex, ite_eq_right h]

open Classical in
/-- The universal query passes exactly when the Boolean expression is
true at every source value. -/
theorem meaning_forallOracle {a : Ty} (q : Expr a .bool) :
    meaning (forallOracle q) = Completion.embed (if ∀ v, q.eval v = true then I else ⊥) := by
  refine (meaning_subtest_of_domain q a.isTest_guard (fun _ => True) ?_ ?_).trans ?_
  · intro x hx
    obtain ⟨v, hv⟩ := (a.testable.total_iff _).mp (a.total_cast_of_pass hx)
    exact ⟨hx, v, hv, trivial⟩
  · exact fun v _ => a.pass_guard_encode v
  · simp only [true_implies]

open Classical in
/-- A universal implication passes exactly when every source value
satisfying the premise satisfies the conclusion. -/
theorem meaning_implicationOracle {a : Ty} (p q : Expr a .bool) :
    meaning (implicationOracle p q) =
      Completion.embed (if ∀ v, p.eval v = true → q.eval v = true then I else ⊥) := by
  refine meaning_subtest_of_domain q p.isTest_premise (fun v => p.eval v = true)
    (fun _ => p.passes_premise_iff.mp) ?_
  exact fun v hp => p.passes_premise_iff.mpr ⟨a.pass_guard_encode v, v, (a.testable.total_encode v).1, hp⟩

end Hstar.GuardedExport
