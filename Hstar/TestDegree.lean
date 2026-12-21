module

import Hstar.Pair.JoinObstruction
public import Hstar.JoinDegree
public import Hstar.TestingLogic
import Hstar.Testable

/-! # Separate costs for passing a test and raising an error -/

@[expose] public section

namespace Hstar.TestingLogic

open Observation (Behavior)
open Observation.Behavior

local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "TOP" => (Top.top : Behavior)

/-- A uniform bound for reproducing a particular output value. -/
def ResultBound (k : Nat) (f y : Behavior) : Prop :=
  ∀ s : Finset Behavior, app f (s.sup id) = y →
    ∃ t ⊆ s, t.card ≤ k ∧ app f (t.sup id) = y

theorem ResultBound.indexed {k : Nat} {f y : Behavior} (h : ResultBound k f y)
    {ι : Type} (s : Finset ι) (v : ι → Behavior) (he : app f (s.sup v) = y) :
    ∃ t ⊆ s, t.card ≤ k ∧ app f (t.sup v) = y := by
  classical
  obtain ⟨u, hu, hc, he'⟩ := h (s.image v) (by simpa [Finset.sup_image] using he)
  have pick (x : ↥u) : ∃ i ∈ s, v i = x.val := Finset.mem_image.mp (hu x.property)
  choose i hi hv using pick
  let t := u.attach.image i
  have ht : t ⊆ s := Finset.image_subset_iff.mpr (fun x _ => hi x)
  refine ⟨t, ht, Finset.card_image_le.trans (by simpa using hc),
    le_antisymm ((app_mono le_rfl (Finset.sup_mono ht)).trans_eq he)
      (he'.ge.trans (app_mono le_rfl (Finset.sup_le fun x hx => ?_)))⟩
  exact (hv ⟨x, hx⟩).ge.trans (Finset.le_sup
    (Finset.mem_image_of_mem i (Finset.mem_attach u ⟨x, hx⟩)))

theorem ResultBound.mono {k l : Nat} {f y : Behavior} (h : ResultBound k f y)
    (hkl : k ≤ l) : ResultBound l f y := by
  intro s hs
  obtain ⟨t, ht, hc, he⟩ := h s hs
  exact ⟨t, ht, hc.trans hkl, he⟩

structure TestDegree (p e : Nat) (f : Behavior) : Prop where
  test : IsTest f
  pass : ResultBound p f I
  error : ResultBound e f TOP

namespace TestDegree

variable {p e q d k : Nat} {f g : Behavior}

theorem degree (h : TestDegree p e f) : JoinDegree (max p e) f := by
  intro s z hn
  rcases h.test.isSemi (s.sup id) with hb | hp | he
  · exact (hn (hb.le.trans _root_.bot_le)).elim
  · obtain ⟨t, ht, hc, h'⟩ := h.pass s hp
    exact ⟨t, ht, hc.trans (le_max_left _ _), fun hle => hn ((hp.trans h'.symm).le.trans hle)⟩
  · obtain ⟨t, ht, hc, h'⟩ := h.error s he
    exact ⟨t, ht, hc.trans (le_max_right _ _), fun hle => hn ((he.trans h'.symm).le.trans hle)⟩

theorem error_of_degree (ht : IsTest f) (h : JoinDegree e f) : ResultBound e f TOP := by
  intro s hs
  have hn : ¬ app f (s.sup id) ≤ I := fun he =>
    Verdict.identity_ne_top (le_antisymm _root_.le_top (hs.ge.trans he))
  obtain ⟨t, ht', hc, he⟩ := h s I hn
  refine ⟨t, ht', hc, ?_⟩
  rcases ht.isSemi (t.sup id) with hb | hp | he'
  · exact (he (hb.le.trans _root_.bot_le)).elim
  · exact (he hp.le).elim
  · exact he'

/-- The right computation is needed only after the left test passes. -/
theorem tested_degree (h : TestDegree p e f) (hg : JoinDegree k g) :
    JoinDegree (max e (p + k)) (tested f g) := by
  classical
  intro s z hn
  rw [tested_apply] at hn
  rcases h.test.isSemi (s.sup id) with hb | hp | he
  · exact (hn (by rw [hb, bot_apply]; exact _root_.bot_le)).elim
  · rw [hp, Behavior.identity_apply] at hn
    obtain ⟨u, hu, cu, eu⟩ := h.pass s hp
    obtain ⟨v, hv, cv, ev⟩ := hg s z hn
    refine ⟨u ∪ v, Finset.union_subset hu hv,
      (Finset.card_union_le _ _).trans ((Nat.add_le_add cu cv).trans (le_max_right _ _)), ?_⟩
    rw [tested_apply, Finset.sup_union]
    intro hle
    apply ev
    exact (Behavior.identity_apply _).ge.trans
      ((app_mono (eu.ge.trans (app_mono le_rfl le_sup_left)) (app_mono le_rfl le_sup_right)).trans hle)
  · obtain ⟨u, hu, cu, eu⟩ := h.error s he
    refine ⟨u, hu, cu.trans (le_max_left _ _), ?_⟩
    rwa [tested_apply, eu, top_apply, ← top_apply (app g (s.sup id)), ← he]

private theorem both (hf : TestDegree p e f) (hg : TestDegree q d g)
    {r : Behavior} (hr : ∀ x, Passes r x ↔ Passes f x ∧ Passes g x) :
    ResultBound (p + q) r I := by
  classical
  intro s hs
  obtain ⟨h₁, h₂⟩ := (hr _).mp hs
  obtain ⟨u, hu, cu, eu⟩ := hf.pass s h₁
  obtain ⟨v, hv, cv, ev⟩ := hg.pass s h₂
  have hl := Finset.union_subset hu hv
  refine ⟨u ∪ v, hl, (Finset.card_union_le _ _).trans (Nat.add_le_add cu cv), (hr _).mpr ?_⟩
  have mid {x : Behavior} {t : Finset Behavior} (ht : t ⊆ u ∪ v)
      (h : Passes x (s.sup id)) (h' : app x (t.sup id) = I) : Passes x ((u ∪ v).sup id) :=
    le_antisymm ((app_mono le_rfl (Finset.sup_mono hl)).trans_eq h)
      (h'.ge.trans (app_mono le_rfl (Finset.sup_mono ht)))
  exact ⟨mid Finset.subset_union_left h₁ eu, mid Finset.subset_union_right h₂ ev⟩

theorem seq (hf : TestDegree p e f) (hg : TestDegree q d g) :
    TestDegree (p + q) (max e (p + d)) (tested f g) := by
  classical
  have ht : IsTest (tested f g) := (isTest_iff _).mpr fun x => by
    rw [tested_apply]
    exact isSemi_app (hf.test.isSemi x) (hg.test.isSemi x)
  refine ⟨ht, both hf hg ?_, ?_⟩
  · intro x
    unfold Passes
    rw [tested_apply]
    rcases hf.test.isSemi x with h | h | h <;>
      simp [h, bot_apply, top_apply, Behavior.identity_apply, Ne.symm identity_ne_bot,
        Ne.symm Verdict.identity_ne_top]
  intro s hs
  rw [tested_apply] at hs
  rcases hf.test.isSemi (s.sup id) with hb | hp | he
  · simp [hb, bot_apply] at hs
  · rw [hp, Behavior.identity_apply] at hs
    obtain ⟨u, hu, cu, eu⟩ := hf.pass s hp
    obtain ⟨v, hv, cv, ev⟩ := hg.error s hs
    refine ⟨u ∪ v, Finset.union_subset hu hv,
      (Finset.card_union_le _ _).trans ((Nat.add_le_add cu cv).trans (le_max_right _ _)), ?_⟩
    rw [tested_apply, Finset.sup_union]
    exact le_antisymm _root_.le_top ((Behavior.identity_apply TOP).ge.trans
      (app_mono (eu.ge.trans (app_mono le_rfl le_sup_left))
        (ev.ge.trans (app_mono le_rfl le_sup_right))))
  · obtain ⟨u, hu, cu, eu⟩ := hf.error s he
    exact ⟨u, hu, cu.trans (le_max_left _ _), by rw [tested_apply, eu, top_apply]⟩

private theorem either_error (hf : TestDegree p e f) (hg : TestDegree q d g)
    {r : Behavior} (hr : ∀ x, app r x = TOP ↔ app f x = TOP ∨ app g x = TOP) :
    ResultBound (max e d) r TOP := by
  intro s hs
  rcases (hr _).mp hs with h | h
  · obtain ⟨u, hu, cu, eu⟩ := hf.error s h
    exact ⟨u, hu, cu.trans (le_max_left _ _), (hr _).mpr (.inl eu)⟩
  · obtain ⟨u, hu, cu, eu⟩ := hg.error s h
    exact ⟨u, hu, cu.trans (le_max_right _ _), (hr _).mpr (.inr eu)⟩

private theorem error_iff (a : Verdict) : a.val = TOP ↔ a = .error :=
  ⟨fun h => Verdict.val_injective (a₂ := .error) h, fun h => h ▸ rfl⟩

theorem and (hf : TestDegree p e f) (hg : TestDegree q d g) :
    TestDegree (p + q) (max e d) (testAnd f g) := by
  refine ⟨hf.test.and hg.test, both hf hg (fun _ => testAnd_pass_iff hf.test hg.test),
    either_error hf hg ?_⟩
  intro x
  obtain ⟨a, ha⟩ := hf.test.verdict x
  obtain ⟨b, hb⟩ := hg.test.verdict x
  rw [testAnd_apply_val ha hb, ha, hb, error_iff, error_iff, error_iff]
  cases a <;> cases b <;> decide

theorem or (hf : TestDegree p e f) (hg : TestDegree q d g) :
    TestDegree (max p q) (max e d) (testOr f g) := by
  refine ⟨hf.test.or hg.test, ?_, either_error hf hg ?_⟩
  · intro s hs
    rw [testOr_apply] at hs
    have pick {a b : Behavior} {k : Nat} (h : ResultBound k a I)
        (hk : k ≤ max p q) (ha : app a (s.sup id) = I) (he : a ⊔ b = f ⊔ g) :
        ∃ t ⊆ s, t.card ≤ max p q ∧ app (testOr f g) (t.sup id) = I := by
      obtain ⟨t, ht, hc, he'⟩ := h s ha
      refine ⟨t, ht, hc.trans hk, le_antisymm ?_ ?_⟩
      · exact (app_mono le_rfl (Finset.sup_mono ht)).trans_eq ((testOr_apply _ _ _).trans hs)
      · rw [testOr_apply, ← sup_app, ← he, sup_app]
        exact he'.ge.trans le_sup_left
    rcases hf.test.isSemi (s.sup id) with hb | hp | he
    · rw [hb, bot_sup_eq] at hs
      exact pick hg.pass (le_max_right _ _) hs (sup_comm _ _)
    · exact pick hf.pass (le_max_left _ _) hp rfl
    · rw [he, top_sup_eq] at hs
      exact (Verdict.identity_ne_top hs.symm).elim
  · intro x
    obtain ⟨a, ha⟩ := hf.test.verdict x
    obtain ⟨b, hb⟩ := hg.test.verdict x
    rw [testOr_apply_val ha hb, ha, hb, error_iff, error_iff, error_iff]
    cases a <;> cases b <;> decide

end TestDegree
end Hstar.TestingLogic
