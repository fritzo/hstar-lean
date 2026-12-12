module

public import Hstar.Oracle.SemisetCheck
public import Hstar.Oracle.SemisetConsumer
import Hstar.Pair.JoinObstruction

/-!
# The subtest oracle on quoted tests

A direct comparison detects failure. A separate query for inequivalence
detects errors. Both tests are independent of the input spellings.
-/

@[expose] public noncomputable section

namespace Hstar.Subtesting

open Observation Observation.Behavior Quoting TestingLogic ClosedLambda
open PlotkinFlat (quote)
open Completion (embed)

abbrev meaning := QLess.meaning QLess.qlessTable
private abbrev approx := QLess.approx QLess.qlessTable
private theorem directed_approx : Directed (· ≤ ·) approx := QLess.directed_approx _

def qless (x y : OTerm) : OTerm := .app (.app .oracle x) y
def qapp (x y : OTerm) : OTerm := .app (.app (.const QAPP) x) y

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)

/-- Supply one spelling of a closed behavior. -/
def quoted (x : Behavior) : OTerm := .const (QUOTE x)

private theorem meaning_app {x y : OTerm} {a b : Behavior}
    (hx : meaning x = embed a) (hy : meaning y = embed b) :
    meaning (.app x y) = embed (app a b) := by
  exact (Semiset.sem_app _ _).trans (by rw [show Semiset.sem x = _ from hx,
    show Semiset.sem y = _ from hy, Completion.app_embed])

private theorem meaning_qapp {x y : OTerm} {a b : Term}
    (hx : meaning x = embed (quote a)) (hy : meaning y = embed (quote b)) :
    meaning (qapp x y) = embed (quote (.app a b)) := by
  rw [qapp, meaning_app (meaning_app (OTerm.osem_const QAPP) hx) hy, QAPP_quote]

private theorem meaning_binary {f x y : OTerm} {b u v : Behavior}
    (hf : meaning f = Completion.embed b) (hx : meaning x = Completion.embed u)
    (hy : meaning y = Completion.embed v) :
    meaning (.app (.app f x) y) = Completion.embed (app (app b u) v) := by
  exact meaning_app (meaning_app hf hx) hy

/-- Join two terms in the comparison language. -/
def joinTerm (x y : OTerm) : OTerm := .app (.app (.const (Algebra.denote .j)) x) y

theorem meaning_join_of_eq {x y : OTerm} {u v : Behavior}
    (hx : meaning x = Completion.embed u) (hy : meaning y = Completion.embed v) :
    meaning (joinTerm x y) = Completion.embed (u ⊔ v) := by
  rw [joinTerm, meaning_binary (OTerm.osem_const _) hx hy, j_apply]

theorem meaning_qless_of_eq {x y : OTerm} {u v : Behavior}
    (hx : meaning x = Completion.embed u) (hy : meaning y = Completion.embed v) :
    meaning (qless x y) = QLess.QLESS u v := by
  change _ = meaning (qless (.const u) (.const v))
  exact OTerm.osem_app_congr directed_approx
    (OTerm.osem_app_congr directed_approx rfl (hx.trans (OTerm.osem_const _).symm))
    (hy.trans (OTerm.osem_const _).symm)

/-- Guard the inequivalence test so an absent left code stays bottom. -/
def quotedClash (x y : OTerm) : OTerm :=
  .app (.const rawSemi) (.app (qless x (quoted (constant TOP)))
    (.app (.app (.app Semiset.different x) y) (.const TOP)))

open Classical in
private theorem clash_spec {x y : OTerm} {u v : Term}
    (hx : meaning x = embed (quote u)) (hy : meaning y = embed (quote v)) :
    meaning (quotedClash x y) = embed
      (if (Algebra.denote u : Behavior) = Algebra.denote v then ⊥ else TOP) := by
  classical
  have hd : meaning (.app (.app Semiset.different x) y) =
      QLess.verdict ((Algebra.denote u : Behavior) ≠ Algebra.denote v) :=
    (OTerm.osem_app_congr directed_approx
      (OTerm.osem_app_congr directed_approx rfl (hx.trans (OTerm.osem_const _).symm))
      (hy.trans (OTerm.osem_const _).symm)).trans (Semiset.exists_different.choose_spec u v)
  have hg : meaning (qless x (quoted (constant TOP))) = embed Plotkin.idB := by
    rw [quoted, meaning_qless_of_eq hx (OTerm.osem_const _), QUOTE, QLess.QLESS_eq]
    simp only [QLess.sem, denote_termOf, constant, OTerm.osem, OTerm.interp, k_apply, iSup_const,
      Completion.embed_le_iff, QLess.verdict, ite_eq_left (_root_.le_top : (Algebra.denote u : Behavior) ≤ TOP)]
  unfold QLess.verdict at hd
  rw [quotedClash, meaning_app (OTerm.osem_const _) (meaning_app hg
    (meaning_app hd (OTerm.osem_const _))), Plotkin.id_app]
  by_cases he : (Algebra.denote u : Behavior) = Algebra.denote v <;>
    simp [he, Plotkin.id_app, bot_apply, QLess.rawSemi_top, QLess.rawSemi_bot]

private def subtestCore (s t : OTerm) : OTerm :=
  let body := qapp (qapp (.const (quote .s)) s) t
  let joined := qapp (qapp (.const (quote .j)) body) s
  joinTerm (qless s (qapp (.const (quote .k)) body)) (quotedClash joined s)

/-- An error witnessed by an input that passes the antecedent. -/
def SubtestError (s t : Behavior) : Prop := ∃ x, Passes s x ∧ app t x = TOP

/-- A failure witnessed by an input that passes the antecedent. -/
def SubtestFailure (s t : Behavior) : Prop := ∃ x, Passes s x ∧ app t x = ⊥

theorem tested_le_left_iff {s t : Behavior} (hs : IsTest s) (ht : IsTest t) :
    tested s t ≤ s ↔ ¬ SubtestError s t := by
  constructor
  · rintro h ⟨x, hx, he⟩
    have hl := app_mono h (le_refl x)
    rw [tested_apply, show app s x = I from hx, Observation.Behavior.identity_apply, he] at hl
    exact Verdict.identity_ne_top (top_le_iff.mp hl)
  · intro h
    apply Algebra.le_of_app_le
    intro x
    change app (tested s t) x ≤ app s x
    rw [tested_apply]
    rcases hs.isSemi x with h0 | h1 | h2
    · rw [h0, bot_apply]
    · rw [h1, Observation.Behavior.identity_apply]
      rcases ht.isSemi x with he | he | he
      · rw [he]; exact _root_.bot_le
      · rw [he]
      · exact (h ⟨x, h1, he⟩).elim
    · rw [h2, top_apply]

theorem left_le_tested_iff {s t : Behavior} (hs : IsTest s) (ht : IsTest t) :
    s ≤ tested s t ↔ ¬ SubtestFailure s t := by
  constructor
  · rintro h ⟨x, hx, he⟩
    have hl := app_mono h (le_refl x)
    rw [tested_apply, show app s x = I from hx, Observation.Behavior.identity_apply, he] at hl
    exact identity_ne_bot (le_bot_iff.mp hl)
  · intro h
    apply Algebra.le_of_app_le
    intro x
    change app s x ≤ app (tested s t) x
    rw [tested_apply]
    rcases hs.isSemi x with h0 | h1 | h2
    · rw [h0, bot_apply]
    · rw [h1, Observation.Behavior.identity_apply]
      rcases ht.isSemi x with he | he | he
      · exact (h ⟨x, h1, he⟩).elim
      · rw [he]
      · rw [he]; exact _root_.le_top
    · rw [h2, top_apply]

open Classical in
private theorem meaning_subtestCore {a t : Term} {sq tq : OTerm}
    (hsq : meaning sq = embed (quote a)) (htq : meaning tq = embed (quote t))
    (hs : IsTest (Algebra.denote a)) (ht : IsTest (Algebra.denote t)) :
    meaning (subtestCore sq tq) = embed
      (if SubtestError (Algebra.denote a) (Algebra.denote t) then TOP else
        if SubtestFailure (Algebra.denote a) (Algebra.denote t) then ⊥ else I) := by
  classical
  have hb := meaning_qapp (meaning_qapp (OTerm.osem_const (X := approx)
    (quote .s)) hsq) htq
  have hj := meaning_qapp (meaning_qapp (OTerm.osem_const (X := approx)
    (quote .j)) hb) hsq
  have hk := meaning_qapp (OTerm.osem_const (X := approx) (quote .k)) hb
  have hp := meaning_qless_of_eq hsq hk
  rw [QLess.QLESS_const] at hp
  change _ = QLess.verdict ((Algebra.denote a : Behavior) ≤
    tested (Algebra.denote a) (Algebra.denote t)) at hp
  rw [left_le_tested_iff hs ht] at hp
  have he := clash_spec hj hsq
  change _ = embed (if app (app (Algebra.denote .j)
    (tested (Algebra.denote a) (Algebra.denote t))) (Algebra.denote a) =
    (Algebra.denote a : Behavior) then ⊥ else TOP) at he
  rw [j_apply, sup_eq_right, tested_le_left_iff hs ht] at he
  unfold QLess.verdict at hp
  simp only [subtestCore]
  rw [meaning_join_of_eq hp he]
  by_cases h : SubtestError (Algebra.denote a) (Algebra.denote t)
  · simp [h]
  · by_cases hf : SubtestFailure (Algebra.denote a) (Algebra.denote t) <;>
      simp [h, hf, Plotkin.idB]

private def codeCheck (s : OTerm) : OTerm := .app (.const CODE) s

private def codeError (s : OTerm) : OTerm := qless s (.const ⊥)

/-- Supply the same oracle to the comparison and inequivalence queries. -/
def subtestBody : Behavior := lam4 (
  let applyQuoted f x := cst QAPP ⋆ f ⋆ x
  let join x y := cst (Algebra.denote .j) ⋆ x ⋆ y
  let s := cst CODE ⋆ v1
  let t := cst CODE ⋆ v0
  let body := applyQuoted (applyQuoted (cst (quote .s)) s) t
  let joined := applyQuoted (applyQuoted (cst (quote .j)) body) s
  let bot := cst (⊥ : Behavior)
  join (join (v3 ⋆ s ⋆ bot) (v3 ⋆ t ⋆ bot))
    (join (v3 ⋆ s ⋆ applyQuoted (cst (quote .k)) body)
      (cst rawSemi ⋆ (v3 ⋆ joined ⋆ cst (QUOTE (constant TOP)) ⋆ (v2 ⋆ joined ⋆ s ⋆ cst TOP)))))

def subtestOperator : OTerm := .app (.app (.const subtestBody) .oracle) Semiset.different

def subtestOracle (s t : OTerm) : OTerm := .app (.app subtestOperator s) t

private theorem interp_subtestOracle (o : Behavior) (s t : OTerm) :
    OTerm.interp o (subtestOracle s t) = OTerm.interp o
      (joinTerm (joinTerm (codeError (codeCheck s)) (codeError (codeCheck t)))
        (subtestCore (codeCheck s) (codeCheck t))) := by
  simp only [subtestOracle, subtestOperator, subtestBody, OTerm.interp, lam4_apply, Algebra.eval,
    ClosedLambda.eval_cst]
  rfl

private theorem meaning_subtest_expansion (s t : OTerm) :
    meaning (subtestOracle s t) = meaning
      (joinTerm (joinTerm (codeError (codeCheck s)) (codeError (codeCheck t)))
        (subtestCore (codeCheck s) (codeCheck t))) := by
  simp only [OTerm.osem, interp_subtestOracle]

private theorem meaning_codeCheck_of_eq {u : OTerm} {x : Behavior}
    (h : meaning u = Completion.embed x) :
    meaning (codeCheck u) = Completion.embed (app CODE x) :=
  (OTerm.osem_app_congr directed_approx rfl (h.trans (OTerm.osem_const _).symm)).trans
    (OTerm.osem_app_const_const _ _)

private theorem meaning_codeCheck_quoted (x : Behavior) :
    meaning (codeCheck (quoted x)) = Completion.embed (QUOTE x) := by
  rw [quoted, meaning_codeCheck_of_eq (OTerm.osem_const (QUOTE x))]
  rw [QUOTE, CODE_quote]

private theorem meaning_codeError_of_QUOTE {u : OTerm} {x : Behavior}
    (h : meaning u = Completion.embed (QUOTE x)) : meaning (codeError u) = Completion.embed ⊥ := by
  rw [codeError, meaning_qless_of_eq h (OTerm.osem_const _), QLess.QLESS_QUOTE_bot_right, QLess.embed_bot]

private theorem meaning_codeCheck_bot : meaning (codeCheck (.const ⊥)) = Completion.embed ⊥ := by
  rw [meaning_codeCheck_of_eq (OTerm.osem_const _), CODE_bot]

private theorem meaning_qless_bot_of_left {u : OTerm} (h : meaning u = Completion.embed ⊥) (v : OTerm)
    {x : Behavior} (hx : meaning v = Completion.embed x) : meaning (qless u v) = Completion.embed ⊥ := by
  rw [meaning_qless_of_eq h hx, QLess.QLESS_bot_left, QLess.embed_bot]

private theorem meaning_codeError_of_bot {u : OTerm} (h : meaning u = Completion.embed ⊥) :
    meaning (codeError u) = Completion.embed ⊥ :=
  meaning_qless_bot_of_left h (.const ⊥) (OTerm.osem_const _)

private theorem clash_bot {u : OTerm} (hu : meaning u = embed ⊥) (v : OTerm) :
    meaning (quotedClash u v) = embed ⊥ := by
  have hg := meaning_qless_bot_of_left hu (quoted (constant TOP)) (OTerm.osem_const _)
  have h (w : OTerm) : meaning (.app (qless u (quoted (constant TOP))) w) = embed ⊥ := by
    refine (OTerm.osem_app_congr directed_approx (hg.trans (OTerm.osem_const _).symm) rfl).trans ?_
    simp only [OTerm.osem, OTerm.interp, bot_apply, iSup_const]
  rw [quotedClash, meaning_app (OTerm.osem_const _) (h _), QLess.rawSemi_bot]

private theorem meaning_qapp_bot_of_raw {u v : OTerm} {f x : Behavior}
    (hf : meaning u = Completion.embed f) (hx : meaning v = Completion.embed x)
    (h : app (app QAPP f) x = ⊥) : meaning (qapp u v) = Completion.embed ⊥ := by
  rw [qapp, meaning_binary (OTerm.osem_const QAPP) hf hx, h]

private theorem meaning_qapp_bot_of_left {u v : OTerm} {x : Behavior}
    (hu : meaning u = Completion.embed ⊥) (hv : meaning v = Completion.embed x) :
    meaning (qapp u v) = Completion.embed ⊥ := meaning_qapp_bot_of_raw hu hv (QAPP_bot_left x)

private theorem meaning_qapp_bot_of_right {u v : OTerm} {x : Term}
    (hu : meaning u = Completion.embed (quote x)) (hv : meaning v = Completion.embed ⊥) :
    meaning (qapp u v) = Completion.embed ⊥ := meaning_qapp_bot_of_raw hu hv (QAPP_bot_right _)

private theorem meaning_subtestCore_of_bot {s t : OTerm} {x : Behavior}
    (hs : meaning s = Completion.embed x)
    (hb : meaning (qapp (qapp (.const (quote .s)) s) t) = Completion.embed ⊥)
    (hp : QLess.QLESS x ⊥ = ⊥) : meaning (subtestCore s t) = Completion.embed ⊥ := by
  have hk := meaning_qapp_bot_of_right (OTerm.osem_const (X := approx) (quote .k)) hb
  have hj := meaning_qapp_bot_of_right (OTerm.osem_const (X := approx) (quote .j)) hb
  have hj' := meaning_qapp_bot_of_left hj hs
  have h₁ := meaning_qless_of_eq hs hk
  rw [hp, ← QLess.embed_bot] at h₁
  simpa only [subtestCore, bot_sup_eq] using meaning_join_of_eq h₁ (clash_bot hj' s)

/-- A partial antecedent gives failure when the consequent is a proper code. -/
theorem subtestOracle_bot_left (t : Behavior) :
    meaning (subtestOracle (.const ⊥) (quoted t)) = Completion.embed ⊥ := by
  have ht := meaning_codeCheck_quoted t
  have hh := meaning_qapp_bot_of_right (OTerm.osem_const (X := approx) (quote .s))
    meaning_codeCheck_bot
  have hcore := meaning_subtestCore_of_bot meaning_codeCheck_bot (meaning_qapp_bot_of_left hh ht)
    (QLess.QLESS_bot_left ⊥)
  rw [meaning_subtest_expansion, meaning_join_of_eq (meaning_join_of_eq
    (meaning_codeError_of_bot meaning_codeCheck_bot) (meaning_codeError_of_QUOTE ht)) hcore, bot_sup_eq, bot_sup_eq]

/-- A partial consequent gives failure when the antecedent is a proper code. -/
theorem subtestOracle_bot_right (s : Behavior) :
    meaning (subtestOracle (quoted s) (.const ⊥)) = Completion.embed ⊥ := by
  have hs := meaning_codeCheck_quoted s
  have hh := meaning_qapp (OTerm.osem_const (X := approx) (quote .s)) hs
  have hcore := meaning_subtestCore_of_bot hs (meaning_qapp_bot_of_right hh meaning_codeCheck_bot)
    (QLess.QLESS_QUOTE_bot_right s)
  rw [meaning_subtest_expansion, meaning_join_of_eq (meaning_join_of_eq
    (meaning_codeError_of_QUOTE hs) (meaning_codeError_of_bot meaning_codeCheck_bot)) hcore, bot_sup_eq, bot_sup_eq]

open Classical in
theorem subtest_spelling {a t : Term} (hs : IsTest (Algebra.denote a))
    (ht : IsTest (Algebra.denote t)) :
    meaning (subtestOracle (.const (quote a)) (.const (quote t))) = embed
      (if SubtestError (Algebra.denote a) (Algebra.denote t) then TOP else
        if SubtestFailure (Algebra.denote a) (Algebra.denote t) then ⊥ else I) := by
  have hc (u : Term) : meaning (codeCheck (.const (quote u))) = embed (quote u) := by
    rw [meaning_codeCheck_of_eq (OTerm.osem_const _), CODE_quote]
  have he (u : Term) : meaning (codeError (codeCheck (.const (quote u)))) = embed ⊥ := by
    rw [codeError, meaning_qless_of_eq (hc _) (OTerm.osem_const _), QLess.QLESS_bot_right,
      QLess.embed_bot]
  rw [meaning_subtest_expansion, meaning_join_of_eq (meaning_join_of_eq (he a) (he t))
    (meaning_subtestCore (hc a) (hc t) hs ht), bot_sup_eq, bot_sup_eq]

open Classical in
/-- The exact verdict on well-formed quotes. A consequent error on a
passing input takes precedence over a failure on another input. -/
theorem meaning_subtestOracle {s t : Behavior} (hs : IsTest s) (ht : IsTest t) :
    meaning (subtestOracle (quoted s) (quoted t)) = Completion.embed
      (if SubtestError s t then TOP else if SubtestFailure s t then ⊥ else I) := by
  simpa only [quoted, QUOTE, denote_termOf] using subtest_spelling (a := termOf s) (t := termOf t)
    (by rwa [denote_termOf]) (by rwa [denote_termOf])

open Classical in
/-- A single independent spelling from each nonempty sound sample suffices.
The error and failure witnesses are properties of the underlying tests. -/
theorem subtest_partial {a b : OTerm} {u v : Set Term} {s t : Behavior}
    (ha : meaning a = Semiset.pack u) (hb : meaning b = Semiset.pack v)
    (hu : Semiset.Represents u s) (hv : Semiset.Represents v t)
    (hs : IsTest s) (ht : IsTest t) :
    meaning (Semiset.binary subtestOperator a b) = embed
      (if SubtestError s t then TOP else if SubtestFailure s t then ⊥ else I) := by
  refine Semiset.binary_partial ha hb hu hv fun p q hp hq => ?_
  subst s t
  exact subtest_spelling hs ht

private theorem embed_eq_iff (x y : Behavior) : Completion.embed x = Completion.embed y ↔ x = y :=
  Completion.embedding.injective.eq_iff

/-- The oracle's pass verdict is behavioral universal quantification over
the inputs that pass the antecedent. -/
theorem subtestOracle_pass_iff {s t : Behavior} (hs : IsTest s) (ht : IsTest t) :
    meaning (subtestOracle (quoted s) (quoted t)) = Completion.embed I ↔ Subtest s t := by
  classical
  have hsub : Subtest s t ↔ ¬ SubtestFailure s t ∧ ¬ SubtestError s t := by
    change s = tested s t ↔ _
    rw [le_antisymm_iff, left_le_tested_iff hs ht, tested_le_left_iff hs ht]
  rw [meaning_subtestOracle hs ht, embed_eq_iff, hsub]
  by_cases he : SubtestError s t <;> by_cases hf : SubtestFailure s t <;>
    simp [he, hf, Ne.symm Verdict.identity_ne_top, Ne.symm identity_ne_bot]

theorem subtestOracle_error_iff {s t : Behavior} (hs : IsTest s) (ht : IsTest t) :
    meaning (subtestOracle (quoted s) (quoted t)) = Completion.embed TOP ↔ SubtestError s t := by
  classical
  rw [meaning_subtestOracle hs ht, embed_eq_iff]
  by_cases he : SubtestError s t <;> by_cases hf : SubtestFailure s t <;>
    simp [he, hf, Verdict.identity_ne_top]

theorem subtestOracle_fail_iff {s t : Behavior} (hs : IsTest s) (ht : IsTest t) :
    meaning (subtestOracle (quoted s) (quoted t)) = Completion.embed ⊥ ↔
      SubtestFailure s t ∧ ¬ SubtestError s t := by
  classical
  rw [meaning_subtestOracle hs ht, embed_eq_iff]
  by_cases he : SubtestError s t <;> by_cases hf : SubtestFailure s t <;>
    simp [he, hf, identity_ne_bot, Ne.symm Behavior.bot_ne_top]

theorem subtestOracle_pass_trans {r s t : Behavior} (hr : IsTest r) (hs : IsTest s) (ht : IsTest t)
    (hrs : meaning (subtestOracle (quoted r) (quoted s)) = Completion.embed I)
    (hst : meaning (subtestOracle (quoted s) (quoted t)) = Completion.embed I) :
    meaning (subtestOracle (quoted r) (quoted t)) = Completion.embed I :=
  (subtestOracle_pass_iff hr ht).mpr
    (Subtest.trans hr hs ((subtestOracle_pass_iff hr hs).mp hrs) ((subtestOracle_pass_iff hs ht).mp hst))

/-- Increasing the consequent in the information order increases the
oracle's answer. The antecedent varies contravariantly for the pass
judgment, via `subtestOracle_pass_trans` and inclusion of passing inputs. -/
theorem subtestOracle_right_mono {s t u : Behavior} (hs : IsTest s) (ht : IsTest t) (hu : IsTest u)
    (hle : t ≤ u) : meaning (subtestOracle (quoted s) (quoted t)) ≤
      meaning (subtestOracle (quoted s) (quoted u)) := by
  classical
  have herr : SubtestError s t → SubtestError s u := by
    rintro ⟨x, hp, he⟩
    refine ⟨x, hp, top_le_iff.mp ?_⟩
    exact he ▸ app_mono hle (le_refl x)
  have hfail : SubtestFailure s u → SubtestFailure s t := by
    rintro ⟨x, hp, he⟩
    refine ⟨x, hp, le_bot_iff.mp ?_⟩
    exact he ▸ app_mono hle (le_refl x)
  rw [meaning_subtestOracle hs ht, meaning_subtestOracle hs hu, Completion.embed_le_iff]
  by_cases he : SubtestError s u
  · rw [ite_eq_left he]; exact _root_.le_top
  · rw [ite_eq_right he, ite_eq_right (fun h => he (herr h))]
    by_cases hf : SubtestFailure s u
    · rw [ite_eq_left hf, ite_eq_left (hfail hf)]
    · rw [ite_eq_right hf]
      split_ifs
      · exact _root_.bot_le
      · exact le_rfl

/-- Restricting the passing inputs increases the oracle's verdict when
the larger test has no passing input on which the consequent errors. -/
theorem subtestOracle_left_antitone_of_le {r s t : Behavior}
    (hr : IsTest r) (hs : IsTest s) (ht : IsTest t) (hrs : Subtest r s)
    (hle : meaning (subtestOracle (quoted s) (quoted t)) ≤ Completion.embed I) :
    meaning (subtestOracle (quoted s) (quoted t)) ≤
      meaning (subtestOracle (quoted r) (quoted t)) := by
  classical
  have hes : ¬ SubtestError s t := by
    intro he
    rw [(subtestOracle_error_iff hs ht).mpr he, Completion.embed_le_iff] at hle
    exact Verdict.identity_ne_top (top_le_iff.mp hle)
  have includePass : ∀ x, Passes r x → Passes s x := (subtest_iff hr).mp hrs
  have her : ¬ SubtestError r t := fun ⟨x, hp, he⟩ => hes ⟨x, includePass x hp, he⟩
  rw [meaning_subtestOracle hs ht, meaning_subtestOracle hr ht, Completion.embed_le_iff,
    ite_eq_right hes, ite_eq_right her]
  by_cases hf : SubtestFailure s t
  · rw [ite_eq_left hf]; exact _root_.bot_le
  · have hfr : ¬ SubtestFailure r t := fun ⟨x, hp, he⟩ => hf ⟨x, includePass x hp, he⟩
    rw [ite_eq_right hf, ite_eq_right hfr]

/-- Enlarging the set of passing inputs can expose a new error, so the
oracle's full verdict has no unconditional left antitonicity law. -/
theorem subtestOracle_left_antitone_counterexample :
    IsTest (⊥ : Behavior) ∧ IsTest (constant I) ∧ IsTest TOP ∧ Subtest ⊥ (constant I) ∧
      ¬ meaning (subtestOracle (quoted (constant I)) (quoted TOP)) ≤
        meaning (subtestOracle (quoted ⊥) (quoted TOP)) := by
  have hr : IsTest (⊥ : Behavior) := (isTest_iff _).mpr fun x => Or.inl (bot_apply x)
  have hs : IsTest (constant I) := isTest_constant (Or.inr (Or.inl rfl))
  have ht : IsTest TOP := (isTest_iff _).mpr fun x => Or.inr (Or.inr (top_apply x))
  have emptyPass : ∀ x, Passes ⊥ x → False := fun x hp => identity_ne_bot
    (hp.symm.trans (bot_apply x))
  refine ⟨hr, hs, ht, (subtest_iff hr).mpr fun x hp => (emptyPass x hp).elim, ?_⟩
  have he := (subtestOracle_error_iff hs ht).mpr ⟨⊥, constant_apply _ _, top_apply _⟩
  have hp := (subtestOracle_pass_iff hr ht).mpr
    ((subtest_iff hr).mpr fun x hx => (emptyPass x hx).elim)
  rw [he, hp, Completion.embed_le_iff]
  exact fun h => Verdict.identity_ne_top (top_le_iff.mp h)

private theorem interp_joinTerm (o : Behavior) (s t : OTerm) :
    OTerm.interp o (joinTerm s t) = OTerm.interp o s ⊔ OTerm.interp o t := j_apply _ _

private theorem isSemi_qless_interp (i : QLess.Sub QLess.qlessTable)
    (s t : OTerm) : IsSemi (OTerm.interp (approx i) (qless s t)) :=
  QLess.isSemi_oracle _ _ _

private theorem isSemi_subtestInterp (i : QLess.Sub QLess.qlessTable)
    (s t : OTerm) : IsSemi (OTerm.interp (approx i) (subtestOracle s t)) := by
  rw [interp_subtestOracle, interp_joinTerm, interp_joinTerm, subtestCore, interp_joinTerm]
  exact QLess.isSemi_sup (QLess.isSemi_sup (isSemi_qless_interp i _ _) (isSemi_qless_interp i _ _))
    (QLess.isSemi_sup (isSemi_qless_interp i _ _) (isSemi_rawSemi _))

/-- The oracle's result is fixed by `SEMI` on all input terms in the comparison
language, including partial codes and malformed codes. -/
theorem subtestOracle_semi (s t : OTerm) :
    meaning (.app (.const rawSemi) (subtestOracle s t)) = meaning (subtestOracle s t) := by
  simp only [OTerm.osem, OTerm.interp]
  exact congrArg iSup (funext fun i => congrArg Completion.embed
    ((rawSemi_fixed_iff _).mpr (isSemi_subtestInterp i s t)))

private theorem interp_codeCheck_twice (o : Behavior) (s : OTerm) :
    OTerm.interp o (codeCheck (codeCheck s)) = OTerm.interp o (codeCheck s) :=
  CODE_idem _

private theorem interp_subtest_of_codeCheck (o : Behavior) (s t : OTerm) :
    OTerm.interp o (subtestOracle (codeCheck s) (codeCheck t)) =
      OTerm.interp o (subtestOracle s t) := by
  rw [interp_subtestOracle, interp_subtestOracle]
  simp only [joinTerm, codeError, subtestCore, qless, qapp, quotedClash, OTerm.interp]
  simp only [interp_codeCheck_twice]

/-- The subtest operator has type `CODE -> CODE -> SEMI` in the comparison
completion, expressed as a fixed point of the curried arrow cast. -/
theorem subtestOperator_type : meaning (.app
    (.const (TypeConstruction.arrow CODE (TypeConstruction.arrow CODE rawSemi))) subtestOperator) =
    meaning subtestOperator := by
  have h (u v : OTerm) : meaning (.app (.app (.app
      (.const (TypeConstruction.arrow CODE (TypeConstruction.arrow CODE rawSemi)))
        subtestOperator) u) v) = meaning (subtestOracle u v) := by
    apply congrArg iSup
    funext i
    apply congrArg Completion.embed
    change app (app (app (TypeConstruction.arrow CODE (TypeConstruction.arrow CODE rawSemi))
      (OTerm.interp (approx i) subtestOperator)) (OTerm.interp (approx i) u))
      (OTerm.interp (approx i) v) = _
    rw [TypeConstruction.arrow_apply, TypeConstruction.arrow_apply]
    change app rawSemi (OTerm.interp (approx i) (subtestOracle (codeCheck u) (codeCheck v))) = _
    rw [interp_subtest_of_codeCheck, (rawSemi_fixed_iff _).mpr (isSemi_subtestInterp i u v)]
  apply le_antisymm <;> apply (OTerm.osem_le_iff_app directed_approx _ _).mpr <;> intro a <;>
    apply (OTerm.osem_le_iff_app directed_approx _ _).mpr <;> intro b
  · exact (h (.const (ofCode a)) (.const (ofCode b))).le
  · exact (h (.const (ofCode a)) (.const (ofCode b))).ge

private theorem meaning_join_le_top (s t : OTerm) :
    meaning (joinTerm s t) ≤ Completion.embed TOP :=
  iSup_le fun _ => (Completion.embed_le_iff _ _).mpr _root_.le_top

private theorem meaning_join_top_left {s : OTerm} (h : meaning s = Completion.embed TOP) (t : OTerm) :
    meaning (joinTerm s t) = Completion.embed TOP := by
  refine (meaning_join_le_top s t).antisymm ?_
  rw [← h]
  exact iSup_mono fun i => (Completion.embed_le_iff _ _).mpr
    (le_sup_left.trans_eq (interp_joinTerm (approx i) s t).symm)

private theorem meaning_join_top_right (s : OTerm) {t : OTerm} (h : meaning t = Completion.embed TOP) :
    meaning (joinTerm s t) = Completion.embed TOP := by
  refine (meaning_join_le_top s t).antisymm ?_
  rw [← h]
  exact iSup_mono fun i => (Completion.embed_le_iff _ _).mpr
    (le_sup_right.trans_eq (interp_joinTerm (approx i) s t).symm)

private theorem codeError_top_of_malformed {u : OTerm} {x : Behavior}
    (h : meaning u = Completion.embed x) (hx : app CODE x = TOP) :
    meaning (codeError (codeCheck u)) = Completion.embed TOP := by
  have hu := (meaning_codeCheck_of_eq h).trans (congrArg Completion.embed hx)
  rw [codeError, meaning_qless_of_eq hu (OTerm.osem_const _), QLess.QLESS_top_left]

theorem subtestOracle_error_left {u : OTerm} {x : Behavior} (h : meaning u = Completion.embed x)
    (hx : app CODE x = TOP) (v : OTerm) : meaning (subtestOracle u v) = Completion.embed TOP := by
  rw [meaning_subtest_expansion]
  exact meaning_join_top_left (meaning_join_top_left (codeError_top_of_malformed h hx) _) _

theorem subtestOracle_error_right (u : OTerm) {v : OTerm} {x : Behavior}
    (h : meaning v = Completion.embed x) (hx : app CODE x = TOP) :
    meaning (subtestOracle u v) = Completion.embed TOP := by
  rw [meaning_subtest_expansion]
  exact meaning_join_top_left (meaning_join_top_right _ (codeError_top_of_malformed h hx)) _

/-- Negation detects failure by comparison and error by inequivalence. -/
def quotedNot (p : OTerm) : OTerm :=
  let i := OTerm.const (quote Term.identity)
  let joined := qapp (qapp (.const (quote .j)) p) i
  joinTerm (qless p (.const (quote (.app .k QLess.botTerm)))) (quotedClash joined i)

theorem quotedNot_spelling (v : Verdict) (t : Term) (ht : Algebra.denote t = v.val) :
    meaning (quotedNot (.const (quote t))) =
      embed (match v with | .fail => I | .pass => ⊥ | .error => TOP) := by
  classical
  have hp := QLess.QLESS_const t QLess.botTerm
  rw [QLess.botTerm, denote_termOf, ht] at hp
  have hj := meaning_qapp (meaning_qapp (OTerm.osem_const (X := approx) (quote .j))
    (OTerm.osem_const (quote t))) (OTerm.osem_const (quote Term.identity))
  have he := clash_spec hj (OTerm.osem_const (X := approx) (quote Term.identity))
  change _ = embed (if app (app (Algebra.denote .j) (Algebra.denote t)) I = I then ⊥ else TOP) at he
  rw [ht, j_apply] at he
  change meaning (qless (.const (quote t)) (.const (quote (.app .k (termOf ⊥))))) = _ at hp
  unfold QLess.verdict at hp
  simp only [quotedNot, QLess.botTerm]
  rw [meaning_join_of_eq hp he]
  cases v <;> simp [Verdict.val, Plotkin.idB, identity_ne_bot, Ne.symm Verdict.identity_ne_top]

theorem meaning_quotedNot (v : Verdict) : meaning (quotedNot (quoted v.val)) =
    embed (match v with | .fail => I | .pass => ⊥ | .error => TOP) :=
  by cases v <;> exact quotedNot_spelling _ _ (denote_termOf _)

end Hstar.Subtesting
