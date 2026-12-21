module

public import Hstar.ArrowObserver
public import Hstar.TestDegree
import Hstar.SelectionData
import Hstar.Pair.JoinObstruction
import Hstar.ArrowDegree

/-! # Exact cost of testing a finite prefix of a Boolean function -/

@[expose] public noncomputable section

namespace Hstar.TestingLogic.Testable

open Observation (Behavior)
open Observation.Behavior TypeConstruction

local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "F" => falseSelector
local notation "TOP" => (Top.top : Behavior)

def boolAt (x : Behavior) : Behavior := Algebra.comp bool.testOn (evalAt x)

theorem boolAt_apply (x f : Behavior) :
    app (boolAt x) f = app boolTest (app boolCast (app f x)) := by
  rw [boolAt, Behavior.comp_apply, evalAt_apply, testOn_apply]
  rfl

theorem boolAt_degree (x : Behavior) : TestDegree 1 2 (boolAt x) := by
  have ht : IsTest (boolAt x) := (isTest_iff _).mpr fun f => by
    rw [boolAt, Behavior.comp_apply]
    exact bool.isTest_testOn.isSemi _
  have hd : JoinDegree 2 (boolAt x) :=
    (JoinDegree.comp_evalAt_iff _).mpr (SelectionBound.bool.degree closure_boolCast boolTest)
  refine ⟨ht, ?_, TestDegree.error_of_degree ht hd⟩
  intro s hs
  have he : ∃ f ∈ s, app f x ≠ ⊥ := by
    by_contra! h
    have hb : app (s.sup id) x = ⊥ := by
      rw [Plotkin.finset_sup_app]
      exact le_bot_iff.mp (Finset.sup_le fun f hf => (h f hf).le)
    rw [boolAt_apply, hb, boolCast_bot, boolTest_bot] at hs
    exact identity_ne_bot hs.symm
  obtain ⟨f, hf, hne⟩ := he
  refine ⟨{f}, Finset.singleton_subset_iff.mpr hf, by simp, ?_⟩
  rw [Finset.sup_singleton, id, boolAt_apply]
  have hl := (app_mono (le_refl (boolAt x)) (Finset.le_sup (f := id) hf)).trans_eq hs
  rw [id, boolAt_apply] at hl
  rcases boolCast_range (app f x) with e | e | e | e
  · rw [e, boolTest_top] at hl
    exact (Verdict.identity_ne_top (le_antisymm _root_.le_top hl)).elim
  · rw [e]
    exact boolTest_true
  · rw [e]
    exact boolTest_false
  · exact (hne e).elim

def boolPrefix (n : Nat) : Behavior :=
  Algebra.comp (evalAt (numeral n))
    (Algebra.comp (checkPrefix boolTest) (arrow natType boolCast))

theorem boolPrefix_zero : boolPrefix 0 = constant I := by
  apply Behavior.ext
  intro x
  rw [boolPrefix, Behavior.comp_apply, evalAt_apply, Behavior.comp_apply, checkPrefix_zero,
    constant_apply]

theorem boolPrefix_succ (n : Nat) :
    boolPrefix (n + 1) = tested (boolAt (numeral n)) (boolPrefix n) := by
  apply Behavior.ext
  intro x
  simp only [boolPrefix, Behavior.comp_apply, evalAt_apply, checkPrefix_succ, arrow_apply,
    natType_numeral, tested_apply, boolAt_apply]

theorem boolPrefix_cost (n : Nat) : TestDegree n (n + 1) (boolPrefix n) := by
  induction n with
  | zero =>
    rw [boolPrefix_zero]
    refine ⟨isTest_constant (.inr (.inl rfl)), fun s _ => ⟨∅, by simp, by simp, constant_apply _ _⟩,
      fun s h => ?_⟩
    exact (Verdict.identity_ne_top ((constant_apply _ _).symm.trans h)).elim
  | succ n ih =>
    rw [boolPrefix_succ]
    have h := (boolAt_degree (numeral n)).seq ih
    rwa [max_eq_right (by omega : 2 ≤ 1 + (n + 1)), Nat.add_comm 1 n, Nat.add_comm 1 (n + 1)] at h

/-- The first two inputs conflict at zero. Each later input alone
supplies the next Boolean, so all are needed to reach that error. -/
private def conflict : Nat → Behavior
  | 0 => point F 0
  | i + 1 => point K i

private theorem conflict_pos (s : Finset Nat) (n : Nat) :
    app (s.sup conflict) (numeral (n + 1)) = if n + 2 ∈ s then K else ⊥ := by
  rw [Plotkin.finset_sup_app]
  split
  · rename_i h
    refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.le_sup_of_le h ?_)
    · cases i <;> simp [conflict, point_apply]
      split <;> simp
    · simp [conflict, point_apply]
  · rename_i h
    refine le_bot_iff.mp (Finset.sup_le fun i hi => ?_)
    cases i with
    | zero => simp [conflict, point_apply]
    | succ i =>
      have : n + 1 ≠ i := fun e => h (by rw [← e] at hi; exact hi)
      simp [conflict, point_apply, this]

private theorem conflict_zero (s : Finset Nat) :
    app (s.sup conflict) (numeral 0) = (if 0 ∈ s then F else ⊥) ⊔ (if 1 ∈ s then K else ⊥) := by
  rw [Plotkin.finset_sup_app]
  refine le_antisymm (Finset.sup_le fun i hi => ?_) (sup_le ?_ ?_)
  · match i with
    | 0 => simp [conflict, point_apply, hi]
    | 1 => simp [conflict, point_apply, hi]
    | _ + 2 => simp [conflict, point_apply]
  · split
    · rename_i h
      exact Finset.le_sup_of_le h (by simp [conflict, point_apply])
    · exact _root_.bot_le
  · split
    · rename_i h
      exact Finset.le_sup_of_le h (by simp [conflict, point_apply])
    · exact _root_.bot_le

private theorem conflict_error (s : Finset Nat) (n : Nat) :
    ¬ app (boolPrefix (n + 1)) (s.sup conflict) ≤ I ↔ Finset.range (n + 2) ⊆ s := by
  have ht : app boolTest K = I := boolTest_true
  induction n with
  | zero =>
    have hf : app boolTest F = I := boolTest_false
    have hn : ¬ TOP ≤ I := fun h => Verdict.identity_ne_top (le_antisymm _root_.le_top h)
    have hfk : F ⊔ K = Algebra.denote Term.j := (sup_comm _ _).trans k_sup_false
    rw [boolPrefix_succ, boolPrefix_zero, tested_apply, boolAt_apply, constant_apply, conflict_zero]
    have hr : Finset.range 2 ⊆ s ↔ 0 ∈ s ∧ 1 ∈ s := by
      rw [Finset.range_add_one, Finset.range_one, Finset.insert_subset_iff,
        Finset.singleton_subset_iff, and_comm]
    rw [hr]
    by_cases h₀ : 0 ∈ s <;> by_cases h₁ : 1 ∈ s <;>
      simp [h₀, h₁, hfk, boolCast_join, boolCast_false, boolCast_k, boolCast_bot, boolTest_bot,
        boolTest_top, hf, ht, hn, top_apply, bot_apply, Behavior.identity_apply]
  | succ n ih =>
    rw [boolPrefix_succ (n + 1), tested_apply, boolAt_apply, conflict_pos, Finset.range_add_one,
      Finset.insert_subset_iff]
    by_cases h : n + 2 ∈ s <;>
      simp [h, boolCast_k, ht, Behavior.identity_apply, boolCast_bot, boolTest_bot, bot_apply, ih]

theorem boolPrefix_degree_iff (n k : Nat) :
    JoinDegree k (boolPrefix (n + 1)) ↔ n + 2 ≤ k := by
  constructor
  · intro h
    obtain ⟨s, _, hs, he⟩ := h.indexed (Finset.range (n + 2)) conflict I
      ((conflict_error _ n).mpr (Finset.Subset.refl _))
    simpa using (Finset.card_le_card ((conflict_error _ n).mp he)).trans hs
  · intro h
    exact (boolPrefix_cost (n + 1)).degree.mono (by omega)

theorem boolPrefix_testDegree_iff (n p e : Nat) :
    TestDegree p e (boolPrefix (n + 1)) ↔ n + 1 ≤ p ∧ n + 2 ≤ e := by
  classical
  constructor
  · intro h
    constructor
    · have hs (s : Finset Nat) :
          app (boolPrefix (n + 1)) (s.sup (point K)) = I ↔ Finset.range (n + 1) ⊆ s := by
        rw [boolPrefix, Behavior.comp_apply, evalAt_apply, Behavior.comp_apply]
        have he := checkPrefix_points bool true natType_numeral boolCast_bot s (n + 1)
        change app (app (checkPrefix boolTest) (app (arrow natType boolCast)
          (s.sup (point K)))) (numeral (n + 1)) = _ at he
        rw [he]
        split <;> simp_all [Ne.symm identity_ne_bot]
      obtain ⟨s, _, hc, he⟩ := h.pass.indexed (Finset.range (n + 1)) (point K)
        ((hs _).mpr (Finset.Subset.refl _))
      simpa using (Finset.card_le_card ((hs _).mp he)).trans hc
    · have he : TestDegree (n + 1) e (boolPrefix (n + 1)) :=
        ⟨h.test, (boolPrefix_cost _).pass, h.error⟩
      have := (boolPrefix_degree_iff n _).mp he.degree
      omega
  · rintro ⟨hp, he⟩
    have h := boolPrefix_cost (n + 1)
    exact ⟨h.test, h.pass.mono hp, h.error.mono he⟩

end Hstar.TestingLogic.Testable
