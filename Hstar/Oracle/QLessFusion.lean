module

public import Hstar.Oracle.QLess
public import Hstar.Oracle.CompletedApplication
public import Hstar.Oracle.CompletedCast

/-! # Eliminating stratified comparisons over oracle programs

At an arbitrary table the outer query runs one semantic step later
than the program it compares. At the least fixed point both coincide.
-/

@[expose] public noncomputable section

namespace Hstar.QLess

open Observation Observation.Behavior PlotkinFlat ClosedLambda
open Completion (embed)
open Plotkin (idB idB_ne_bot id_app)

/-- Compare a pure left side with an oracle program. -/
def test (R : Table) (a : Behavior) (m : OTerm) :=
  verdict (embed a ≤ meaning R m)

theorem test_step (R : Table) (t : Term) (m : OTerm) :
    meaning (step R) (ask (quote t) (quote m.abs)) = test R (Algebra.denote t) m := by
  rw [meaning_ask_quote]
  change verdict (embed (Algebra.denote t) ≤ sem R m.abs) = _
  rw [sem_abs]
  rfl

theorem test_true (t : Term) (m : OTerm) :
    QLESS (quote t) (quote m.abs) = test qlessTable (Algebra.denote t) m := by
  rw [← test_step, show step qlessTable = qlessTable from OrderHom.map_lfp step]
  rfl

theorem verdict_and (P Q : Prop) :
    Completion.app (verdict P) (verdict Q) = verdict (P ∧ Q) := by
  classical
  unfold verdict
  rw [Completion.app_embed]
  by_cases hp : P <;> simp [hp, id_app, bot_apply]

theorem verdict_or (P Q : Prop) :
    verdict P ⊔ verdict Q = verdict (P ∨ Q) := by
  classical
  by_cases hp : P <;> by_cases hq : Q <;> simp [verdict, hp, hq, embed_bot]

theorem test_bot (R : Table) (m : OTerm) : test R ⊥ m = embed idB := by
  simp [test, verdict, embed_bot]

theorem test_const (R : Table) (a b : Behavior) :
    test R a (.const b) = verdict (a ≤ b) := by
  rw [test, show meaning R (.const b) = embed b from OTerm.osem_const _, Completion.embed_le_iff]

theorem test_join_left (R : Table) (a b : Behavior) (m : OTerm) :
    test R (a ⊔ b) m = Completion.app (test R a m) (test R b m) := by
  rw [test, Completion.embed_sup_le_iff, test, test, verdict_and]

theorem test_anti (R : Table) {a b : Behavior} (h : a ≤ b) (m : OTerm) :
    test R b m ≤ test R a m := by
  unfold test verdict
  split_ifs with hb ha
  · exact le_rfl
  · exact (ha (((Completion.embed_le_iff _ _).mpr h).trans hb)).elim
  all_goals exact Completion.embed_bot_le _

/-- Identity recognizes success on the two possible verdicts. -/
theorem test_verdict {R : Table} {m : OTerm} {P : Prop} (h : meaning R m = verdict P) :
    test R idB m = meaning R m := by
  classical
  rw [test, h]
  by_cases hp : P <;> simp [verdict, hp, Completion.embed_le_iff, idB_ne_bot]

theorem test_query (R : Table) (a b : Term) :
    test R idB (ask (quote a) (quote b)) = meaning R (ask (quote a) (quote b)) :=
  test_verdict (meaning_ask_quote _ _ _)

/-- A nested comparison of a known query against identity is redundant. -/
theorem nested_query (a b : Term) :
    QLESS (quote Term.identity) (quote (ask (quote a) (quote b)).abs) =
      QLESS (quote a) (quote b) := by
  rw [test_true]
  exact test_query _ _ _

theorem test_and {R : Table} {m n : OTerm} {P Q : Prop}
    (hm : meaning R m = verdict P) (hn : meaning R n = verdict Q) :
    test R idB (.app m n) = verdict (P ∧ Q) := by
  have h : meaning R (.app m n) = verdict (P ∧ Q) := by
    rw [show meaning R (.app m n) = Completion.app (meaning R m) (meaning R n)
      from (Completion.app_osem (directed_approx R) _ _).symm, hm, hn, verdict_and]
  exact (test_verdict h).trans h

theorem test_or {R : Table} {m n : OTerm} {P Q : Prop}
    (hm : meaning R m = verdict P) (hn : meaning R n = verdict Q) :
    test R idB (m.joinTerm n) = verdict (P ∨ Q) := by
  have h : meaning R (m.joinTerm n) = verdict (P ∨ Q) := by
    rw [show meaning R (m.joinTerm n) = meaning R m ⊔ meaning R n
      from OTerm.osem_joinTerm _ _, hm, hn, verdict_or]
  exact (test_verdict h).trans h

private theorem quote_order {t u : Term} (h : quote t ≤ quote u) : t = u := by
  by_contra hn
  have he := app_mono (le_refl (app eqC (quote t))) h
  rw [eq_quote, eq_quote, ite_eq_left rfl, ite_eq_right hn] at he
  exact idB_ne_bot (le_bot_iff.mp he)

/-- Even with constant programs, unrestricted right join splitting loses
a true comparison. The two free codes are incomparable. -/
theorem right_join_counterexample (R : Table) :
    ∃ a b c : Behavior, test R a (.const (b ⊔ c)) ≠
      test R a (.const b) ⊔ test R a (.const c) := by
  let b := quote Term.s
  let c := quote Term.k
  have hb : ¬ b ⊔ c ≤ b := fun h => (show Term.k ≠ Term.s by decide)
    (quote_order (le_sup_right.trans h))
  have hc : ¬ b ⊔ c ≤ c := fun h => (show Term.s ≠ Term.k by decide)
    (quote_order (le_sup_left.trans h))
  refine ⟨b ⊔ c, b, c, ?_⟩
  rw [test_const, test_const, test_const, verdict_or]
  intro e
  have he := e.le
  simp only [verdict, ite_eq_left (le_refl (b ⊔ c)), ite_eq_right (not_or.mpr ⟨hb, hc⟩),
    Completion.embed_le_iff, le_bot_iff] at he
  exact idB_ne_bot he

end Hstar.QLess
