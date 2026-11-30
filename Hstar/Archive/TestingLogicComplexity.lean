module

public import Hstar.TestingLogic
import Hstar.Semi.Wall
import Hstar.Pair.JoinObstruction
import Hstar.StrictPairCompleteness
import Mathlib.Computability.Halting
public import Hstar.ConvergenceUndecidable
import Hstar.ConvergenceRE

/-!
# Complexity of passing a test (TL7)

For a closed test `t` and closed term `x`, `t x >= I` iff `t x` converges, and
`t x <= I` iff `t x BOT` diverges. So on tests, "x passes t" is the
intersection of an r.e. set of pairs with a co-r.e. one. Over all closed tests
and terms, "x passes t" is neither r.e. nor co-r.e.: both directions already
hold for the single test `SEMI`, by reductions from the halting problem.
-/

@[expose] public noncomputable section

namespace Hstar.TestingLogic

open Observation Observation.Behavior
open PartrecCompiler

local notation "TOP" => (Top.top : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)

/-! ## Comparisons with `I` on tests -/

theorem identity_le_iff_ne_bot {v : Behavior} (hv : IsSemi v) : I ≤ v ↔ v ≠ ⊥ := by
  rcases hv with rfl | rfl | rfl
  · exact ⟨fun h => absurd (le_bot_iff.mp h) identity_ne_bot, fun h => absurd rfl h⟩
  · exact ⟨fun _ => identity_ne_bot, fun _ => le_rfl⟩
  · exact ⟨fun _ => (Observation.Behavior.bot_ne_top).symm, fun _ => le_top⟩

theorem le_identity_iff_app_bot {v : Behavior} (hv : IsSemi v) : v ≤ I ↔ app v ⊥ = ⊥ := by
  rw [le_identity_iff_semi_bot, ← rawSemi_eq_semiCandidate, (rawSemi_fixed_iff v).mpr hv]

/-- TL7: for a closed test `t`, `t x >= I` iff `t x` converges. -/
theorem test_identity_le_iff_converges {t : Term} (ht : IsTest (Algebra.denote t)) (x : Term) :
    I ≤ app (Algebra.denote t) (Algebra.denote x) ↔ Converges (.ofTerm (.app t x)) := by
  rw [converges_iff_ne_bot, ← denote_eq, identity_le_iff_ne_bot (ht.isSemi _)]
  rfl

/-- TL7: for a closed test `t`, `t x <= I` iff `t x BOT` diverges. -/
theorem test_le_identity_iff_not_converges {t : Term} (ht : IsTest (Algebra.denote t)) (x : Term) :
    app (Algebra.denote t) (Algebra.denote x) ≤ I ↔
      ¬ Converges (.ofTerm (.app (.app t x) .bottom)) := by
  rw [converges_iff_ne_bot, ← denote_eq, not_not, le_identity_iff_app_bot (ht.isSemi _)]
  change _ ↔ app (app (Algebra.denote t) (Algebra.denote x)) (Algebra.denote .bottom) = ⊥
  rw [denote_bottom]

/-- TL7: on closed tests, passing is convergence of `t x` and divergence of `t x BOT`. -/
theorem test_passes_iff {t : Term} (ht : IsTest (Algebra.denote t)) (x : Term) :
    app (Algebra.denote t) (Algebra.denote x) = I ↔
      Converges (.ofTerm (.app t x)) ∧ ¬ Converges (.ofTerm (.app (.app t x) .bottom)) := by
  rw [← test_identity_le_iff_converges ht, ← test_le_identity_iff_not_converges ht]
  exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => h.2.antisymm h.1⟩

/-! ## Numbered pairs -/

/-- Numbered pairs `(t, x)` with `t x` convergent. -/
def ApplyConvergesCode (n : ℕ) : Prop :=
  ∃ t x : Term, Nat.pair (encodeTerm t) (encodeTerm x) = n ∧ Converges (.ofTerm (.app t x))

/-- Numbered pairs `(t, x)` with `t x BOT` convergent. -/
def ApplyBotConvergesCode (n : ℕ) : Prop :=
  ∃ t x : Term, Nat.pair (encodeTerm t) (encodeTerm x) = n ∧
    Converges (.ofTerm (.app (.app t x) .bottom))

/-- Numbered pairs `(t, x)` with `t` a test. -/
def TestCode (n : ℕ) : Prop :=
  ∃ t x : Term, Nat.pair (encodeTerm t) (encodeTerm x) = n ∧ IsTest (Algebra.denote t)

/-- Numbered pairs `(t, x)` with `t` a test and `x` passing `t`. -/
def PassesCode (n : ℕ) : Prop :=
  ∃ t x : Term, Nat.pair (encodeTerm t) (encodeTerm x) = n ∧ IsTest (Algebra.denote t) ∧
    app (Algebra.denote t) (Algebra.denote x) = I

theorem encodeTerm_eq_add_three {u : Term} {n : ℕ} (h : encodeTerm u = n + 3) :
    ∃ t x : Term, u = .app t x ∧ Nat.pair (encodeTerm t) (encodeTerm x) = n := by
  cases u with
  | s => simp [encodeTerm] at h
  | k => simp [encodeTerm] at h
  | j => simp [encodeTerm] at h
  | app t x => exact ⟨t, x, rfl, by simpa [encodeTerm] using h⟩

theorem pair_injective {t x t' x' : Term}
    (h : Nat.pair (encodeTerm t) (encodeTerm x) = Nat.pair (encodeTerm t') (encodeTerm x')) :
    t = t' ∧ x = x' := by
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp h
  exact ⟨encodeTerm_injective h1, encodeTerm_injective h2⟩

theorem applyConvergesCode_iff (n : ℕ) : ApplyConvergesCode n ↔ ConvergesCode (n + 3) := by
  constructor
  · rintro ⟨t, x, rfl, h⟩
    exact ⟨.app t x, rfl, h⟩
  · rintro ⟨u, hu, h⟩
    obtain ⟨t, x, rfl, hn⟩ := encodeTerm_eq_add_three hu
    exact ⟨t, x, hn, h⟩

theorem applyBotConvergesCode_iff (n : ℕ) :
    ApplyBotConvergesCode n ↔ ConvergesCode (Nat.pair (n + 3) (encodeTerm .bottom) + 3) := by
  constructor
  · rintro ⟨t, x, rfl, h⟩
    exact ⟨.app (.app t x) .bottom, rfl, h⟩
  · rintro ⟨u, hu, h⟩
    obtain ⟨v, w, rfl, hn⟩ := encodeTerm_eq_add_three hu
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hn
    obtain ⟨t, x, rfl, hn'⟩ := encodeTerm_eq_add_three h1
    rw [encodeTerm_injective h2] at h
    exact ⟨t, x, hn', h⟩

/-- TL7: the pairs `(t, x)` with `t x` convergent form an r.e. set; on tests
these are the pairs with `t x >= I`. -/
theorem applyConvergesCode_re : REPred ApplyConvergesCode := by
  have hG : Computable fun n : ℕ => n + 3 :=
    Computable.succ.comp (Computable.succ.comp Computable.succ)
  have hre : REPred fun n : ℕ => ConvergesCode (n + 3) := Partrec.comp convergence_re hG
  exact hre.of_eq fun n => (applyConvergesCode_iff n).symm

/-- TL7: the pairs `(t, x)` with `t x BOT` convergent form an r.e. set; on
tests its complement is the pairs with `t x <= I`. -/
theorem applyBotConvergesCode_re : REPred ApplyBotConvergesCode := by
  have hG : Computable fun n : ℕ => Nat.pair (n + 3) (encodeTerm .bottom) + 3 :=
    Computable.succ.comp (Computable.succ.comp (Computable.succ.comp
      ((Primrec₂.natPair.to_comp).comp
        (Computable.succ.comp (Computable.succ.comp Computable.succ)) (Computable.const _))))
  have hre : REPred fun n : ℕ => ConvergesCode (Nat.pair (n + 3) (encodeTerm .bottom) + 3) :=
    Partrec.comp convergence_re hG
  exact hre.of_eq fun n => (applyBotConvergesCode_iff n).symm

/-- TL7: passing is a test pair in the r.e. set and outside the other r.e. set. -/
theorem passesCode_iff (n : ℕ) :
    PassesCode n ↔ TestCode n ∧ ApplyConvergesCode n ∧ ¬ ApplyBotConvergesCode n := by
  constructor
  · rintro ⟨t, x, rfl, ht, hp⟩
    obtain ⟨hc, hd⟩ := (test_passes_iff ht x).mp hp
    refine ⟨⟨t, x, rfl, ht⟩, ⟨t, x, rfl, hc⟩, ?_⟩
    rintro ⟨t', x', he, hc'⟩
    obtain ⟨rfl, rfl⟩ := pair_injective he
    exact hd hc'
  · rintro ⟨⟨t, x, rfl, ht⟩, ⟨t', x', he, hc⟩, hd⟩
    obtain ⟨rfl, rfl⟩ := pair_injective he
    exact ⟨t', x', rfl, ht, (test_passes_iff ht x').mpr ⟨hc, fun h => hd ⟨t', x', rfl, h⟩⟩⟩

theorem passesCode_pair_iff (t x : Term) :
    PassesCode (Nat.pair (encodeTerm t) (encodeTerm x)) ↔
      IsTest (Algebra.denote t) ∧ app (Algebra.denote t) (Algebra.denote x) = I := by
  constructor
  · rintro ⟨t', x', he, ht, hp⟩
    obtain ⟨rfl, rfl⟩ := pair_injective he
    exact ⟨ht, hp⟩
  · rintro ⟨ht, hp⟩
    exact ⟨t, x, rfl, ht, hp⟩

theorem passesCode_semi_iff (x : Term) :
    PassesCode (Nat.pair (encodeTerm .rawSemi) (encodeTerm x)) ↔
      app rawSemi (Algebra.denote x) = I := by
  rw [passesCode_pair_iff]
  exact and_iff_right isTest_rawSemi

/-! ## Reductions from the halting problem -/

theorem computable_encode_app {α : Type} [Primcodable α] {f g : α → Term}
    (hf : Computable fun a => encodeTerm (f a)) (hg : Computable fun a => encodeTerm (g a)) :
    Computable fun a => encodeTerm (.app (f a) (g a)) := by
  have : Computable fun a => Nat.pair (encodeTerm (f a)) (encodeTerm (g a)) + 3 :=
    Computable.succ.comp (Computable.succ.comp (Computable.succ.comp
      ((Primrec₂.natPair.to_comp).comp hf hg)))
  exact this

section Reductions

variable (U : Term)
  (hU : ∀ c : Nat.Partrec.Code, app (Algebra.denote U) (num (Encodable.encode c)) = natCode.val (c.eval 0))

include hU in
theorem denote_haltTerm (c : Nat.Partrec.Code) :
    (Algebra.denote (haltTerm U c) : Behavior) = natCode.val (c.eval 0) := by
  change app (Algebra.denote U) (Algebra.denote (numTerm _)) = _
  rw [denote_numTerm, hU]

theorem num_apply_identity (m : ℕ) :
    app (app (num m) I) (app (Algebra.denote .k) I) = I := by
  cases m with
  | zero => exact k_apply _ _
  | succ m => rw [num_succ_apply, k_apply]

/-- `J I (DIV h)`: passes SEMI iff `h` diverges. -/
def divergeWitness (h : Term) : Term := .app (.app .j .identity) (.app .div h)

/-- `h I (K I)`: passes SEMI iff the numeral `h` converges. -/
def convergeWitness (h : Term) : Term := .app (.app h .identity) (.app .k .identity)

include hU in
theorem divergeWitness_passes (c : Nat.Partrec.Code) :
    PassesCode (Nat.pair (encodeTerm .rawSemi) (encodeTerm (divergeWitness (haltTerm U c)))) ↔
      ¬ (c.eval 0).Dom := by
  rw [passesCode_semi_iff]
  change app rawSemi (app (app (Algebra.denote .j) I) (app div (Algebra.denote (haltTerm U c))))
    = I ↔ _
  rw [j_apply, denote_haltTerm U hU]
  by_cases hd : (c.eval 0).Dom
  · rw [div_eq_top_of_ne_bot (num_val_ne_bot hd), sup_top_eq,
      (rawSemi_fixed_iff _).mpr (Or.inr (Or.inr rfl))]
    exact ⟨fun h => absurd h.symm Verdict.identity_ne_top, fun h => absurd hd h⟩
  · rw [natCode.val_of_not_dom hd, div_bot, sup_bot_eq,
      (rawSemi_fixed_iff _).mpr (Or.inr (Or.inl rfl))]
    exact ⟨fun _ => hd, fun _ => rfl⟩

include hU in
theorem convergeWitness_passes (c : Nat.Partrec.Code) :
    PassesCode (Nat.pair (encodeTerm .rawSemi) (encodeTerm (convergeWitness (haltTerm U c)))) ↔
      (c.eval 0).Dom := by
  rw [passesCode_semi_iff]
  change app rawSemi (app (app (Algebra.denote (haltTerm U c)) I) (app (Algebra.denote .k) I))
    = I ↔ _
  rw [denote_haltTerm U hU]
  by_cases hd : (c.eval 0).Dom
  · rw [natCode.val_of_mem (Part.get_mem hd)]
    change app rawSemi (app (app (num _) I) (app (Algebra.denote .k) I)) = I ↔ _
    rw [num_apply_identity, (rawSemi_fixed_iff _).mpr (Or.inr (Or.inl rfl))]
    exact ⟨fun _ => hd, fun _ => rfl⟩
  · rw [natCode.val_of_not_dom hd, bot_apply, bot_apply,
      (rawSemi_fixed_iff _).mpr (Or.inl rfl)]
    exact ⟨fun h => absurd h.symm identity_ne_bot, fun h => absurd h hd⟩

theorem computable_witness (w : Term → Term)
    (hw : ∀ {α : Type} [Primcodable α] {f : α → Term},
      (Computable fun a => encodeTerm (f a)) → Computable fun a => encodeTerm (w (f a))) :
    Computable fun c => Nat.pair (encodeTerm .rawSemi) (encodeTerm (w (haltTerm U c))) :=
  (Primrec₂.natPair.to_comp).comp (Computable.const _) (hw (computable_haltTerm U))

end Reductions

/-- TL7: "x passes t", over closed tests `t` and terms `x`, is not r.e. -/
theorem passes_not_re : ¬ REPred PassesCode := by
  intro h
  obtain ⟨U, hU⟩ := exists_universal
  have hG := computable_witness U divergeWitness fun hf =>
    computable_encode_app (computable_encode_app (Computable.const _) (Computable.const _))
      (computable_encode_app (Computable.const _) hf)
  have hre : REPred fun c => PassesCode
      (Nat.pair (encodeTerm .rawSemi) (encodeTerm (divergeWitness (haltTerm U c)))) :=
    Partrec.comp h hG
  exact ComputablePred.halting_problem_not_re 0
    (hre.of_eq fun c => divergeWitness_passes U hU c)

/-- TL7: "x passes t", over closed tests `t` and terms `x`, is not co-r.e. -/
theorem passes_not_co_re : ¬ REPred fun n => ¬ PassesCode n := by
  intro h
  obtain ⟨U, hU⟩ := exists_universal
  have hG := computable_witness U convergeWitness fun hf =>
    computable_encode_app (computable_encode_app hf (Computable.const _))
      (Computable.const _)
  have hre : REPred fun c => ¬ PassesCode
      (Nat.pair (encodeTerm .rawSemi) (encodeTerm (convergeWitness (haltTerm U c)))) :=
    Partrec.comp h hG
  exact ComputablePred.halting_problem_not_re 0
    (hre.of_eq fun c => not_congr (convergeWitness_passes U hU c))

/-- TL7: "x passes t" is undecidable. -/
theorem passes_undecidable : ¬ ComputablePred PassesCode :=
  fun h => passes_not_re h.to_re

end Hstar.TestingLogic
