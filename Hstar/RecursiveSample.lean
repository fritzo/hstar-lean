module

public import Hstar.ListSelection
public import Hstar.NatSelection
import Mathlib.Order.Filter.AtTopBot.Basic
public import Hstar.A.Eventual
public import Hstar.CastBound
import Hstar.FiniteCastSample
import Hstar.NatDegree

/-! # Single-pair observations of Scott naturals and list prefixes -/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable Filter

local notation "TOP" => (Top.top : Behavior)
local notation "SUC" => (Algebra.denote Term.inr : Behavior)

private theorem terminal : CastBound TOP 1 0 := by
  refine ⟨natPrefix_closure 0, ⟨{TOP}, by simp, fun x => by simp [top_apply]⟩, ?_⟩
  intro ι v
  refine ⟨∅, by simp, fun y hy _ _ => ?_⟩
  rw [top_apply] at hy
  exact _root_.le_top.trans_eq hy

theorem natPrefix_bound (n : Nat) : ∃ m k, CastBound (natPrefix n) m k := by
  induction n with
  | zero => exact ⟨_, _, terminal⟩
  | succ n ih =>
    obtain ⟨_, _, h⟩ := ih
    exact ⟨_, _, h.maybe⟩

theorem CastBound.listPrefix_bound {a : Behavior} {m k : Nat} (ha : CastBound a m k)
    (n : Nat) : ∃ r d, CastBound (listPrefix a n) r d := by
  induction n with
  | zero => exact ⟨_, _, terminal⟩
  | succ n ih =>
    obtain ⟨_, _, h⟩ := ih
    exact ⟨_, _, (ha.prod h).maybe⟩

theorem CastBound.list_eventually_sample {a : Behavior} {m k : Nat} (ha : CastBound a m k)
    (n : Nat) (f g : Behavior) (hg : ∀ x, app g (app (listPrefix a n) x) = app g x) :
    ∀ᶠ b in atTop, app g (app (listType a) (app (samplePair b) f)) =
      app g (app (listType a) (app aConstructor f)) := by
  obtain ⟨_, _, hc, ⟨ys, _, hr⟩, _⟩ := ha.listPrefix_bound n
  have he (x) : app g (app (listType a) x) = app g (app (listPrefix a n) x) := by
    rw [← hg (app (listType a) x), listPrefix_apply_listType ha.closed]
  exact (hc.eventually_sample ys hr f).mono fun b hb => by rw [he, he, hb]

private theorem eventual_partial (f : Behavior)
    (ht : app natTest (app natType (app aConstructor f)) = ⊥)
    (n : Nat) (hn : unfold SUC n ≤ app natType (app aConstructor f)) :
    ∀ᶠ b in atTop, unfold SUC n ≤ app natType (app (samplePair b) f) := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => _root_.bot_le
  | succ n ih =>
    by_cases h : app aConstructor f ≤ unfold SUC n
    · have he := (app_mono (le_refl natType) h).trans_eq (nat_partial_closed n)
      have hm : unfold SUC n ≤ unfold SUC (n + 1) := by
        clear h he hn ih
        induction n with
        | zero => exact _root_.bot_le
        | succ _ hi => exact app_mono le_rfl hi
      exact (ih (hm.trans hn)).mono fun _ e => hn.trans (he.trans e)
    refine (samplePair_eventually_comparison f (unfold SUC n)).mono fun b hb => ?_
    have ht' := le_bot_iff.mp ((app_mono (le_refl natTest)
      (app_mono (le_refl natType) (app_mono (samplePair_le b) (le_refl f)))).trans_eq ht)
    exact (nat_bot_split (natType_isClosure.idempotent _) ht' n).resolve_left
      fun e => h (hb.mp ((natType_isClosure.extensive _).trans e))

theorem natType_eventually_sample (f : Behavior)
    (h : app natType (app aConstructor f) ≠ fixed SUC) :
    ∀ᶠ b in atTop, app natType (app (samplePair b) f) = app natType (app aConstructor f) := by
  by_cases ht : app natTest (app natType (app aConstructor f)) = ⊥
  · obtain ⟨n, hn⟩ := (nat_bot_cases (natType_isClosure.idempotent _) ht).resolve_left h
    exact (eventual_partial f ht n hn.ge).mono fun b hb =>
      le_antisymm (app_mono le_rfl (app_mono (samplePair_le b) le_rfl)) (hn.le.trans hb)
  obtain ⟨n, hn⟩ := natType_reflect _ ht
  obtain ⟨_, _, hc, ⟨ys, _, hr⟩, _⟩ := natPrefix_bound n
  exact (hc.eventually_sample ys hr f).mono fun b hb =>
    (hn _ (app_mono (samplePair_le b) le_rfl) hb.ge).symm

/-- Even at the infinite successor spine each comparison eventually agrees. -/
theorem natType_eventually_comparison (f g z : Behavior) :
    ∀ᶠ b in atTop, app g (app natType (app (samplePair b) f)) ≤ z ↔
      app g (app natType (app aConstructor f)) ≤ z := by
  by_cases h : app natType (app aConstructor f) = fixed SUC
  · by_cases he : app g (app natType (app aConstructor f)) ≤ z
    · exact Eventually.of_forall fun b => ⟨fun _ => he, fun _ =>
        (app_mono le_rfl (app_mono le_rfl (app_mono (samplePair_le b) le_rfl))).trans he⟩
    have hn := he
    rw [h, PlotkinFlat.app_fixed_le_iff] at hn
    obtain ⟨n, hn⟩ := not_forall.mp hn
    have ht : app natTest (app natType (app aConstructor f)) = ⊥ := by
      rw [h, ← natLimit_closed]
      exact (nat.testOn_apply _).symm.trans natLimit_test
    exact (eventual_partial f ht n ((unfold_le_fixed _ _).trans_eq h.symm)).mono fun _ hb =>
      ⟨fun e => (hn ((app_mono le_rfl hb).trans e)).elim, fun e => (he e).elim⟩
  exact (natType_eventually_sample f h).mono fun _ hb => by rw [hb]

theorem natType_instance_comparison (f g z : Behavior) :
    app g (app natType (app aConstructor f)) ≤ z ↔
      ∀ p : JoinDegree.Instance, app g (app natType (JoinDegree.callback f p)) ≤ z := by
  constructor
  · intro h p
    have he := app_mono (pair_le_aConstructor p.property) (le_refl f)
    rw [Behavior.pair_apply] at he
    exact (app_mono le_rfl (app_mono le_rfl he)).trans h
  intro h
  obtain ⟨b, hb⟩ := (natType_eventually_comparison f g z).exists
  apply hb.mp
  rw [samplePair, widthPair, Behavior.pair_apply]
  exact h ⟨(_, _), widthPair_admissible (sampleWidth b)⟩

end Hstar.TypeConstruction
