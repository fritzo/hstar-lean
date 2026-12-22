module

import Hstar.Pair.JoinObstruction
public import Hstar.FixedPointUniqueness
public import Hstar.JoinDegreeCalculus
public import Hstar.TestableNat
import Hstar.InfiniteSuccessor
import Hstar.NatSelection

/-!
# The exact obstruction to selecting Scott naturals

The values on which the test returns BOT form a chain. The only way
to lose exact finite selection is to approach the infinite successor
spine without ever attaining it.
-/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic TestingLogic.Testable

local notation "TOP" => (Top.top : Behavior)
local notation "SUC" => (Algebra.denote Term.inr : Behavior)

theorem nat_partial_closed (n : Nat) : app natType (unfold SUC n) = unfold SUC n := by
  induction n with
  | zero => exact (natType_fixed_iff _).mpr (.inr (.inl rfl))
  | succ n ih => exact (natType_fixed_iff _).mpr (.inr (.inr (.inr ⟨_, rfl, ih⟩)))

theorem natLimit_closed : app natType (fixed SUC) = fixed SUC := by
  refine le_antisymm (le_infinite_successor _ ?_) (natType_isClosure.extensive _)
  intro n
  have h : fixed SUC ≤ unfoldFromTop SUC n ∧
      app natType (unfoldFromTop SUC n) = unfoldFromTop SUC n := by
    induction n with
    | zero => exact ⟨_root_.le_top, (natType_fixed_iff _).mpr (.inl rfl)⟩
    | succ n ih =>
      rw [unfoldFromTop]
      exact ⟨(fixed_unfold SUC).trans_le (app_mono le_rfl ih.1),
        (natType_fixed_iff _).mpr (.inr (.inr (.inr ⟨_, rfl, ih.2⟩)))⟩
  exact (app_mono le_rfl h.1).trans_eq h.2

private theorem bot_shape {x : Behavior} (hx : app natType x = x) (ht : app natTest x = ⊥) :
    x = ⊥ ∨ ∃ u, x = inr u ∧ app natType u = u ∧ app natTest u = ⊥ := by
  rcases (natType_fixed_iff _).mp hx with rfl | rfl | rfl | ⟨u, rfl, hu⟩
  · exact (Behavior.bot_ne_top (ht.symm.trans natTest_top)).elim
  · exact .inl rfl
  · exact (identity_ne_bot (natTest_zero.symm.trans ht)).elim
  · exact .inr ⟨u, rfl, hu, (natTest_succ _).symm.trans ht⟩

theorem nat_bot_split {x : Behavior} (hx : app natType x = x) (ht : app natTest x = ⊥)
    (n : Nat) : x ≤ unfold SUC n ∨ unfold SUC (n + 1) ≤ x := by
  induction n generalizing x with
  | zero =>
    rcases bot_shape hx ht with rfl | ⟨u, rfl, _, _⟩
    · exact .inl le_rfl
    · exact .inr (app_mono le_rfl _root_.bot_le)
  | succ n ih =>
    rcases bot_shape hx ht with rfl | ⟨u, rfl, hu, ht'⟩
    · exact .inl _root_.bot_le
    change inr u ≤ inr (unfold SUC n) ∨ inr (unfold SUC (n + 1)) ≤ inr u
    exact (ih hu ht').imp (fun e => app_mono le_rfl e) (fun e => app_mono le_rfl e)

theorem nat_bot_cases {x : Behavior} (hx : app natType x = x) (ht : app natTest x = ⊥) :
    x = fixed SUC ∨ ∃ n, x = unfold SUC n := by
  classical
  by_cases h : ∃ n, x ≤ unfold SUC n
  · right
    have hl := Nat.find_spec h
    refine ⟨Nat.find h, le_antisymm hl ?_⟩
    cases e : Nat.find h with
    | zero => exact _root_.bot_le
    | succ n => exact (nat_bot_split hx ht n).resolve_left (Nat.find_min h (by omega : n < Nat.find h))
  push Not at h
  left
  refine le_antisymm (le_infinite_successor x ?_) ((fixed_le_iff_unfold _ _).mpr ?_)
  · clear h
    intro n
    induction n generalizing x with
    | zero => exact _root_.le_top
    | succ n ih =>
      rcases bot_shape hx ht with rfl | ⟨u, rfl, hu, ht'⟩
      · exact _root_.bot_le
      rw [unfoldFromTop]
      exact app_mono le_rfl (ih hu ht')
  · rintro (_ | n)
    · exact _root_.bot_le
    exact (nat_bot_split hx ht n).resolve_left (h n)

theorem natLimit_mem {ι : Type} (v : ι → Behavior) (s : Finset ι)
    (he : app natType (s.sup v) = fixed SUC) :
    ∃ i ∈ s, app natType (v i) = fixed SUC := by
  classical
  by_contra! hn
  have hp (i : ↥s) : ∃ n, app natType (v i) = unfold SUC n := by
    have hl := (app_mono (le_refl natType) (Finset.le_sup (f := v) i.property)).trans_eq he
    have ht : app natTest (fixed SUC) = ⊥ := by
      rw [← natLimit_closed]
      exact (nat.testOn_apply _).symm.trans natLimit_test
    exact (nat_bot_cases (natType_isClosure.idempotent _)
      (le_bot_iff.mp ((app_mono le_rfl hl).trans_eq ht))).resolve_left (hn _ i.property)
  choose n hn' using hp
  let t := s.attach.image n
  apply natLimit_no_finite t
  rw [natLimit_closed]
  refine le_antisymm (he.ge.trans ((app_mono le_rfl ?_).trans_eq (natType_isClosure.idempotent _)))
    ((app_mono le_rfl (Finset.sup_le fun i _ => unfold_le_fixed _ i)).trans_eq natLimit_closed)
  refine Finset.sup_le fun i hi => (natType_isClosure.extensive _).trans ?_
  rw [hn' ⟨i, hi⟩]
  exact (Finset.le_sup (f := unfold SUC)
    (Finset.mem_image_of_mem n (s.mem_attach ⟨i, hi⟩))).trans (natType_isClosure.extensive _)

/-- An arbitrary trace cover selects exactly when a limit result is attained.
Whenever a finite selection exists, two suffice. -/
theorem natType_cover_iff {ι : Type} (v : ι → Behavior) (x : Behavior)
    (hc : ∀ args, args ∈ x.traces ↔ ∃ i, args ∈ (v i).traces) :
    (∃ s : Finset ι, s.card ≤ 2 ∧ app natType x = app natType (s.sup v)) ↔
    (app natType x = fixed SUC → ∃ i, app natType (v i) = fixed SUC) := by
  classical
  constructor
  · rintro ⟨s, _, he⟩ hl
    obtain ⟨i, _, hi⟩ := natLimit_mem v s (he.symm.trans hl)
    exact ⟨i, hi⟩
  intro hl
  by_cases ht : app natTest (app natType x) = ⊥
  · have hv (i) : app natType (v i) ≤ app natType x :=
      app_mono le_rfl ((traces_le_iff _ _).mp fun args ha => (hc args).mpr ⟨i, ha⟩)
    have single (i) (hi : app natType x ≤ app natType (v i)) :
        ∃ s : Finset ι, s.card ≤ 2 ∧ app natType x = app natType (s.sup v) :=
      ⟨{i}, by simp, by rw [Finset.sup_singleton]; exact le_antisymm hi (hv i)⟩
    rcases nat_bot_cases (natType_isClosure.idempotent _) ht with h | ⟨n, h⟩
    · obtain ⟨i, hi⟩ := hl h
      exact single i (h.trans hi.symm).le
    cases n with
    | zero =>
      exact ⟨∅, by simp, by rw [Finset.sup_empty, h]; exact (nat_partial_closed 0).symm⟩
    | succ n =>
      by_cases he : ∃ i, unfold SUC (n + 1) ≤ app natType (v i)
      · obtain ⟨i, hi⟩ := he
        exact single i (h.le.trans hi)
      have hu (i) : v i ≤ unfold SUC n := by
        have hi := nat_bot_split (natType_isClosure.idempotent (v i))
          (le_bot_iff.mp ((app_mono le_rfl (hv i)).trans_eq ht)) n
        exact (natType_isClosure.extensive _).trans (hi.resolve_right fun e => he ⟨i, e⟩)
      have hx : x ≤ unfold SUC n := by
        apply (traces_le_iff _ _).mp
        intro args ha
        obtain ⟨i, hi⟩ := (hc args).mp ha
        exact (traces_le_iff _ _).mpr (hu i) hi
      have hm := h.ge.trans ((app_mono le_rfl hx).trans_eq (nat_partial_closed n))
      have hlim : fixed SUC ≤ unfold SUC n := fixed_le hm
      exact (natLimit_no_finite {n} (by
        rw [Finset.sup_singleton, natLimit_closed, nat_partial_closed]
        exact le_antisymm hlim (unfold_le_fixed _ _))).elim
  exact natType_cover v x hc ht

theorem natType_aConstructor_iff (g : Behavior) :
    (∃ s : Finset JoinDegree.Instance, s.card ≤ 2 ∧
      app natType (app Behavior.aConstructor g) = app natType (s.sup (JoinDegree.callback g))) ↔
    (app natType (app Behavior.aConstructor g) = fixed SUC →
      ∃ p, app natType (JoinDegree.callback g p) = fixed SUC) :=
  natType_cover_iff _ _ (JoinDegree.callback_cover g)

theorem natType_finite (s : Finset Behavior) :
    ∃ t ⊆ s, t.card ≤ 2 ∧ app natType (s.sup id) = app natType (t.sup id) := by
  classical
  let v : ↥s → Behavior := Subtype.val
  have hc (args) : args ∈ (s.sup id).traces ↔ ∃ i, args ∈ (v i).traces := by
    constructor
    · apply Finset.sup_induction (p := fun y : Behavior => args ∈ y.traces → ∃ i, args ∈ (v i).traces)
      · simp [traces_bot]
      · intro a ha b hb
        rw [traces_sup]
        exact fun h => Or.elim h ha hb
      · exact fun y hy h => ⟨⟨y, hy⟩, h⟩
    · rintro ⟨i, hi⟩
      exact (traces_le_iff _ _).mpr (Finset.le_sup (f := id) i.property) hi
  have h (he : app natType (s.sup id) = fixed SUC) : ∃ i, app natType (v i) = fixed SUC := by
    obtain ⟨x, hx, hx'⟩ := natLimit_mem id s he
    exact ⟨⟨x, hx⟩, hx'⟩
  obtain ⟨t, ht, he⟩ := (natType_cover_iff v _ hc).mpr h
  exact ⟨t.image v, Finset.image_subset_iff.mpr (fun i _ => i.property),
    Finset.card_image_le.trans ht, by rw [Finset.sup_image]; exact he⟩

theorem natType_degree (g : Behavior) : JoinDegree 2 (Algebra.comp g natType) := by
  intro s z hn
  obtain ⟨t, ht, hc, he⟩ := natType_finite s
  refine ⟨t, ht, hc, ?_⟩
  rwa [Behavior.comp_apply, he, ← Behavior.comp_apply] at hn

theorem natType_comparison (f g z : Behavior) :
    app f (app natType (app Behavior.aConstructor g)) ≤ z ↔
      ∀ t : Finset JoinDegree.Instance, t.card ≤ 2 →
        app f (app natType (t.sup (JoinDegree.callback g))) ≤ z := by
  simpa only [Behavior.comp_apply] using (natType_degree f).aConstructor_iff g z

end Hstar.TypeConstruction
