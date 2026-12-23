module

public import Hstar.Diffusion.BehavioralMetric
public import Hstar.Oracle.CompletedApplication
import Hstar.Oracle.CompletedLimits

/-! # Which tables of positive probe answers describe completed behaviors? -/

@[expose] public section

namespace Hstar.Observation.Completion

open Behavior (lhsAccepts lhsAccepts_mono)

/-- A closed probe succeeds on some pure approximation of the value. -/
def answers (X : Completion) : Set Term :=
  {p | ∃ x : Behavior, embed x ≤ X ∧ lhsAccepts p x}

theorem mem_answers (X : Completion) (p : Term) :
    p ∈ answers X ↔ app (embed (Algebra.denote p)) X ≠ embed ⊥ := by
  rw [app_right]
  constructor
  · rintro ⟨x, hx, hp⟩ h
    have he := le_iSup (fun b : Below X => embed (Behavior.app (Algebra.denote p) b.val))
      ⟨x, hx⟩
    rw [h, embed_le_iff] at he
    exact hp (le_bot_iff.mp he)
  · intro h
    by_contra hn
    apply h
    refine le_antisymm (iSup_le fun x => ?_) (embed_bot_le _)
    rw [embed_le_iff]
    exact le_of_eq (by_contra fun ha => hn ⟨_, x.property, ha⟩)

/-- A pure explanation introduces no forbidden successes. -/
def Fits (T : Set Term) (x : Behavior) : Prop :=
  ∀ p, lhsAccepts p x → p ∈ T

theorem fits_answers (X : Completion) (x : Behavior) : Fits (answers X) x ↔ embed x ≤ X := by
  refine ⟨fun h args hx => ?_, fun h p hp => ⟨x, h, hp⟩⟩
  obtain ⟨p, hp⟩ := Behavior.exists_term (Behavior.stackMap (args.map Behavior.ofCode))
  have he (z : Behavior) : lhsAccepts p z ↔ args ∈ z.traces := by
    rw [lhsAccepts, hp, Behavior.stackMap_apply, Behavior.trace_iff_applyList_ne_bot]
  obtain ⟨y, hy, ha⟩ := h p ((he x).mpr hx)
  exact hy ((he y).mp ha)

theorem answers_le_iff (X Y : Completion) : answers X ⊆ answers Y ↔ X ≤ Y := by
  constructor
  · intro h args ha
    obtain ⟨x, hx, hX⟩ := X.covered ha
    exact (fits_answers Y x).mp (fun p hp => h ⟨x, hX, hp⟩) hx
  · rintro h p ⟨x, hx, hp⟩
    exact ⟨x, hx.trans h, hp⟩

theorem answers_embed (x : Behavior) (p : Term) : p ∈ answers (embed x) ↔ lhsAccepts p x := by
  constructor
  · rintro ⟨y, hy, hp⟩
    exact lhsAccepts_mono p ((embed_le_iff _ _).mp hy) hp
  · exact fun hp => ⟨x, le_rfl, hp⟩

/-- One pure explanation agrees on any finite experiment, including negative answers. -/
theorem answers_finite (X : Completion) (s : Finset Term) :
    ∃ x : Behavior, embed x ≤ X ∧ ∀ p ∈ s, lhsAccepts p x ↔ p ∈ answers X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, embed_bot_le _, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨x, hx, hs⟩ := ih
    obtain ⟨y, hy, hp⟩ : ∃ y : Behavior, embed y ≤ X ∧ (p ∈ answers X → lhsAccepts p y) := by
      by_cases h : p ∈ answers X
      · obtain ⟨y, hy, hp⟩ := h
        exact ⟨y, hy, fun _ => hp⟩
      · exact ⟨x, hx, fun a => (h a).elim⟩
    have hxy := (embed_sup_le_iff x y X).mpr ⟨hx, hy⟩
    refine ⟨_, hxy, fun q hq => ⟨fun a => ⟨_, hxy, a⟩, fun a => ?_⟩⟩
    rcases Finset.mem_insert.mp hq with rfl | h
    · exact lhsAccepts_mono _ le_sup_right (hp a)
    · exact lhsAccepts_mono _ le_sup_left ((hs q h).mpr a)

/-- Positive evidence has shared explanations, and joining compatible explanations
cannot create a forbidden observation. -/
theorem exists_answers_iff (T : Set Term) :
    (∃ X, answers X = T) ↔
      (∀ s : Finset Term, ∃ x, Fits T x ∧ ∀ p ∈ s, lhsAccepts p x ↔ p ∈ T) ∧
      ∀ x y, Fits T x → Fits T y → Fits T (x ⊔ y) := by
  constructor
  · rintro ⟨X, rfl⟩
    simp only [fits_answers, embed_sup_le_iff]
    exact ⟨answers_finite X, fun _ _ hx hy => ⟨hx, hy⟩⟩
  rintro ⟨hs, hj⟩
  let W := {x : Behavior // Fits T x}
  obtain ⟨x, hx, _⟩ := hs ∅
  let : Nonempty W := ⟨⟨x, hx⟩⟩
  have hd : Directed (· ≤ ·) (fun w : W => w.val) :=
    fun a b => ⟨⟨_, hj _ _ a.property b.property⟩, le_sup_left, le_sup_right⟩
  refine ⟨⨆ w : W, embed w.val, Set.ext fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, hp⟩
    by_contra h
    have he := embed_app_le_iSup hd (Algebra.denote p) hy
    have hb (w : W) : Behavior.app (Algebra.denote p) w.val = ⊥ :=
      by_contra fun hn => h (w.property p hn)
    simp only [hb, iSup_const, embed_le_iff] at he
    exact hp (le_bot_iff.mp he)
  · intro hp
    obtain ⟨y, hy, ha⟩ := hs {p}
    exact ⟨y, le_iSup (fun w : W => embed w.val) ⟨y, hy⟩, (ha p (by simp)).mpr hp⟩

end Hstar.Observation.Completion
