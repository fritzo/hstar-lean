module

public import Hstar.A.Eventual
public import Hstar.TestingLogic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-! # Simultaneous observations, closure transfer and conjunction for A -/

@[expose] public section

namespace Hstar.Observation.Behavior

open Filter TypeConstruction TestingLogic

private theorem nested_le (f k z : Behavior)
    (hk : ∀ r s, app (app k r) s = app aConstructor (app (app f r) s)) :
    app aConstructor k ≤ z ↔ ∀ r s, Algebra.Admissible r s →
      ∀ t u, Algebra.Admissible t u → app (app (app (app f r) s) t) u ≤ z := by
  change applyList (app aConstructor k) [] ≤ z ↔ _
  rw [aConstructor_head_le_iff]
  simp only [applyList, hk]
  exact forall_congr' fun r => forall_congr' fun s => forall_congr' fun _ =>
    aConstructor_head_le_iff (app (app f r) s) [] z

/-- Exchange two independent head binders, keeping each pair intact. -/
theorem aBind_exchange (f g k l : Behavior)
    (hk : ∀ r s, app (app k r) s = app aConstructor (app (app f r) s))
    (hl : ∀ t u, app (app l t) u = app aConstructor (app (app g t) u))
    (hs : ∀ r s t u, app (app (app (app f r) s) t) u = app (app (app (app g t) u) r) s) :
    app aConstructor k = app aConstructor l := by
  apply le_antisymm
  · apply (nested_le f k _ hk).mpr
    intro r s hr t u ht
    rw [hs]
    exact (nested_le g l _ hl).mp le_rfl t u ht r s hr
  · apply (nested_le g l _ hl).mpr
    intro t u ht r s hr
    rw [← hs]
    exact (nested_le f k _ hk).mp le_rfl r s hr t u ht

theorem aBind_shared_trace (qs : Finset (Behavior × List Code))
    (h : ∀ q ∈ qs, q.2 ∈ (app aConstructor q.1).traces) :
    ∃ r s : Behavior, Algebra.comp r s = Algebra.denote Term.identity ∧
      ∀ q ∈ qs, q.2 ∈ (app (app q.1 r) s).traces := by
  have he : ∀ᶠ b in atTop, ∀ q ∈ qs, q.2 ∈ (app (samplePair b) q.1).traces :=
    (eventually_all_finset qs).mpr fun q hq => samplePair_eventually_trace _ _ (h q hq)
  obtain ⟨b, hb⟩ := he.exists
  refine ⟨_, _, widthPair_exact (sampleWidth b), fun q hq => ?_⟩
  simpa only [samplePair, widthPair, pair_apply] using hb q hq

theorem samplePair_eventually_apply_le (f x z : Behavior) :
    ∀ᶠ b in atTop, app (app (samplePair b) f) x ≤ z ↔ app (app aConstructor f) x ≤ z := by
  by_cases h : app (app aConstructor f) x ≤ z
  · exact Eventually.of_forall fun b =>
      ⟨fun _ => h, fun _ => (app_mono (app_mono (samplePair_le b) le_rfl) le_rfl).trans h⟩
  induction x using Quotient.inductionOn with | h x
  obtain ⟨args, ha, hz⟩ := Set.not_subset.mp (mt (traces_le_iff _ _).mp h)
  have he (u : Behavior) : args ∈ (app u (ofCode x)).traces ↔ x :: args ∈ u.traces := by
    rw [trace_iff_applyList_ne_bot, trace_iff_applyList_ne_bot]
    rfl
  refine (samplePair_eventually_trace f _ ((he _).mp ha)).mono fun _ hb => ?_
  exact ⟨fun e => (hz ((traces_le_iff _ _).mpr e ((he _).mpr hb))).elim, fun e => (h e).elim⟩

theorem aBind_eventually_apply_of_finite_image (f x : Behavior) (ys : Finset Behavior)
    (h : ∀ b, app (app (samplePair b) f) x ∈ ys) :
    ∀ᶠ b in atTop, app (app (samplePair b) f) x = app (app aConstructor f) x := by
  have he : ∀ᶠ b in atTop, ∀ y ∈ ys,
      app (app (samplePair b) f) x ≤ y ↔ app (app aConstructor f) x ≤ y :=
    (eventually_all_finset ys).mpr fun _ _ => samplePair_eventually_apply_le _ _ _
  exact he.mono fun b hb => le_antisymm (app_mono (app_mono (samplePair_le b) le_rfl) le_rfl)
    ((hb _ (h b)).mp le_rfl)

/-- Each input can use its own unbounded set of budgets. -/
theorem isClosure_aBind_of_frequently (f : Behavior)
    (hc : ∀ b, IsClosure (app (samplePair b) f))
    (hit : ∀ x, ∃ᶠ b in atTop, app (app (samplePair b) f) x = app (app aConstructor f) x) :
    IsClosure (app aConstructor f) := by
  have he (x : Behavior) : x ≤ app (app aConstructor f) x :=
    ((hc 0).extensive x).trans (app_mono (app_mono (samplePair_le 0) le_rfl) le_rfl)
  apply isClosure_of_extensive_idempotent he
  intro x
  refine le_antisymm ?_ (he _)
  obtain ⟨b, hb, hx⟩ := ((samplePair_eventually_apply_le f (app (app aConstructor f) x)
    (app (app aConstructor f) x)).and_frequently (hit x)).exists
  apply hb.mp
  rw [← hx, (hc b).idempotent]

theorem isClosure_aBind_of_pointwise_finite (f : Behavior)
    (hc : ∀ b, IsClosure (app (samplePair b) f))
    (hr : ∀ x, ∃ ys : Finset Behavior, ∀ b, app (app (samplePair b) f) x ∈ ys) :
    IsClosure (app aConstructor f) := by
  apply isClosure_aBind_of_frequently f hc
  intro x
  obtain ⟨ys, hy⟩ := hr x
  exact (aBind_eventually_apply_of_finite_image f x ys hy).frequently

/-- Pointwise operations can share the pair even when neither function is
attained as a whole. The callback equation need only hold on the samples. -/
theorem aBind_pointwise_share (f g k : Behavior) (op : Behavior → Behavior → Behavior)
    (hr : ∀ x, ∃ ys : Finset Behavior, ∀ b, app (app (samplePair b) f) x ∈ ys)
    (ht : ∀ x, ∃ ys : Finset Behavior, ∀ b, app (app (samplePair b) g) x ∈ ys)
    (hk : ∀ b x, app (app (samplePair b) k) x =
      op (app (app (samplePair b) f) x) (app (app (samplePair b) g) x)) (x : Behavior) :
    app (app aConstructor k) x =
      op (app (app aConstructor f) x) (app (app aConstructor g) x) := by
  obtain ⟨ys, hy⟩ := hr x
  obtain ⟨zs, hz⟩ := ht x
  obtain ⟨b, hb, hf, hg⟩ := ((samplePair_eventually_apply_le k x
    (op (app (app aConstructor f) x) (app (app aConstructor g) x))).and
      ((aBind_eventually_apply_of_finite_image f x ys hy).and
        (aBind_eventually_apply_of_finite_image g x zs hz))).exists
  have he := hk b x
  rw [hf, hg] at he
  exact le_antisymm (hb.mp he.le)
    (he.ge.trans (app_mono (app_mono (samplePair_le b) le_rfl) le_rfl))

private theorem test_range (f : Behavior) (hf : ∀ b, IsTest (app (samplePair b) f))
    (x : Behavior) : ∃ ys : Finset Behavior, ∀ b, app (app (samplePair b) f) x ∈ ys := by
  classical
  refine ⟨{Verdict.fail.val, Verdict.pass.val, Verdict.error.val}, fun b => ?_⟩
  obtain ⟨v, hv⟩ := (hf b).verdict x
  rw [hv]
  cases v <;> simp

theorem aBind_testAnd (f g k : Behavior)
    (hf : ∀ b, IsTest (app (samplePair b) f)) (hg : ∀ b, IsTest (app (samplePair b) g))
    (hk : ∀ r s, app (app k r) s = testAnd (app (app f r) s) (app (app g r) s)) :
    app aConstructor k = testAnd (app aConstructor f) (app aConstructor g) := by
  apply ext
  intro x
  rw [testAnd_apply]
  refine aBind_pointwise_share f g k (fun p q => app p q ⊔ app q p)
    (test_range f hf) (test_range g hg) ?_ x
  intro b y
  rw [samplePair, widthPair, pair_apply, pair_apply, pair_apply, hk, testAnd_apply]

end Hstar.Observation.Behavior
