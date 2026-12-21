module

public import Hstar.Bool
public import Hstar.A.Applications
public import Mathlib.Data.Finset.Lattice.Fold
import Hstar.JoinContinuity
import Hstar.TypeExamples

/-!
# Bounded witnesses for failure of a join bound

Degree bounds the number of alternatives needed to refute any proposed
upper bound. After the raw Boolean cast a single pair of alternatives
even suffices for all subsequent observations simultaneously.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

local notation "TOP" => (Top.top : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "J" => (Algebra.denote Term.j : Behavior)

/-- Every failed comparison has a small subfamily witnessing it. -/
def JoinDegree (k : Nat) (f : Behavior) : Prop :=
  ∀ (s : Finset Behavior) (z : Behavior), ¬ app f (s.sup id) ≤ z →
    ∃ t ⊆ s, t.card ≤ k ∧ ¬ app f (t.sup id) ≤ z

/-- A separating stack for a failed bound, using at most k alternatives.
The same stack succeeds on the entire input by monotonicity. -/
theorem JoinDegree.separate {k : Nat} {f : Behavior} (h : JoinDegree k f)
    {s : Finset Behavior} {z : Behavior} (hn : ¬ app f (s.sup id) ≤ z) :
    ∃ t ⊆ s, t.card ≤ k ∧ ∃ args, args ∈ (app f (t.sup id)).traces ∧ args ∉ z.traces := by
  obtain ⟨t, ht, hc, he⟩ := h s z hn
  refine ⟨t, ht, hc, ?_⟩
  by_contra! hall
  exact he ((traces_le_iff _ _).mp fun args ha => hall args ha)

theorem joinDegree_one_iff (f : Behavior) : JoinDegree 1 f ↔ PreservesJoin f := by
  classical
  constructor
  · intro h x y
    apply le_antisymm _ (sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right))
    by_contra hn
    obtain ⟨t, ht, hc, he⟩ := h {x, y} (app f x ⊔ app f y) (by simpa using hn)
    apply he
    rcases t.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · exact (app_mono le_rfl (by simp : (∅ : Finset Behavior).sup id ≤ x)).trans le_sup_left
    have hl : t.sup id ≤ u := Finset.sup_le fun v hv => (Finset.card_le_one.mp hc v hv u hu).le
    apply (app_mono le_rfl hl).trans
    rcases Finset.mem_insert.mp (ht hu) with rfl | hy
    · exact le_sup_left
    · rw [Finset.mem_singleton.mp hy]
      exact le_sup_right
  · intro h s z hn
    by_contra! hall
    apply hn
    clear hn
    induction s using Finset.induction_on with
    | empty => exact hall ∅ (by simp) (by simp)
    | @insert x s _ ih =>
      rw [Finset.sup_insert, h]
      exact sup_le (by simpa using hall {x} (by simp) (by simp))
        (ih (fun t ht => hall t (ht.trans (Finset.subset_insert _ _))))

private theorem selectTwo {s : Set Behavior} (hne : s.Nonempty) :
    ∃ a ∈ s, ∃ b ∈ s, ∀ u ∈ s, app rawBoool u ≤ app rawBoool a ⊔ app rawBoool b := by
  obtain ⟨d, hd⟩ := hne
  by_cases ht : ∃ u ∈ s, app rawBoool u = TOP
  · obtain ⟨u, hu, he⟩ := ht
    exact ⟨u, hu, u, hu, by simp [he]⟩
  by_cases hj : ∃ u ∈ s, app rawBoool u = J
  · obtain ⟨u, hu, he⟩ := hj
    refine ⟨u, hu, u, hu, ?_⟩
    intro v hv
    rw [he, sup_idem]
    rcases rawBoool_range v with h | h | h | h | h
    · exact h.le.trans _root_.bot_le
    · exact h.le.trans k_le_join
    · exact h.le.trans false_le_join
    · exact h.le
    · exact (ht ⟨v, hv, h⟩).elim
  have pick (c : Behavior) : ∃ a ∈ s, ∀ u ∈ s, app rawBoool u = c → c ≤ app rawBoool a := by
    by_cases hc : ∃ a ∈ s, app rawBoool a = c
    · obtain ⟨a, ha, he⟩ := hc
      exact ⟨a, ha, fun _ _ _ => he.ge⟩
    exact ⟨d, hd, fun u hu he => (hc ⟨u, hu, he⟩).elim⟩
  obtain ⟨a, ha, h₁⟩ := pick K
  obtain ⟨b, hb, h₂⟩ := pick falseSelector
  refine ⟨a, ha, b, hb, fun u hu => ?_⟩
  rcases rawBoool_range u with h | h | h | h | h
  · exact h.le.trans _root_.bot_le
  · exact h.le.trans ((h₁ u hu h).trans le_sup_left)
  · exact h.le.trans ((h₂ u hu h).trans le_sup_right)
  · exact (hj ⟨u, hu, h⟩).elim
  · exact (ht ⟨u, hu, h⟩).elim

/-- Compress an arbitrary nonempty trace cover, even an infinite one. -/
theorem rawBoool_pair_of_cover {x : Behavior} {s : Set Behavior} (hne : s.Nonempty)
    (hl : ∀ u ∈ s, u ≤ x)
    (hc : ∀ args ∈ x.traces, ∃ u ∈ s, args ∈ u.traces) :
    ∃ a ∈ s, ∃ b ∈ s, app rawBoool x = app rawBoool (a ⊔ b) := by
  obtain ⟨a, ha, b, hb, h⟩ := selectTwo hne
  refine ⟨a, ha, b, hb, le_antisymm ?_ (app_mono le_rfl (sup_le (hl a ha) (hl b hb)))⟩
  rw [rawBoool_preservesJoin]
  apply rawBoool_preservesJoin.app_le_of_trace_cover ⟨a, le_sup_left⟩
  intro args hx
  obtain ⟨u, hu, ho⟩ := hc args hx
  exact ⟨u, ho, h u hu⟩

/-- Two admissible instances suffice for the entire raw Boolean result. -/
theorem rawBoool_aConstructor_pair (f : Behavior) :
    ∃ r s t u : Behavior, Algebra.Admissible r s ∧ Algebra.Admissible t u ∧
      app rawBoool (app aConstructor f) =
        app rawBoool (app (app f r) s ⊔ app (app f t) u) := by
  let family := {v : Behavior | ∃ r s, Algebra.Admissible r s ∧ v = app (app f r) s}
  have hn : family.Nonempty := ⟨_, _, _, Algebra.admissible_identity, rfl⟩
  have hl : ∀ v ∈ family, v ≤ app aConstructor f := by
    rintro _ ⟨r, s, h, rfl⟩
    exact (traces_le_iff _ _).mp fun args hx =>
      (aConstructor_callback_trace_iff f args).mpr ⟨r, s, h, hx⟩
  obtain ⟨_, ⟨r, s, h, rfl⟩, _, ⟨t, u, g, rfl⟩, he⟩ :=
    rawBoool_pair_of_cover hn hl (by
      intro args hx
      obtain ⟨r, s, h, ho⟩ := (aConstructor_callback_trace_iff f args).mp hx
      exact ⟨_, ⟨r, s, h, rfl⟩, ho⟩)
  exact ⟨r, s, t, u, h, g, he⟩

/-- No linearity or strictness assumption on the consumer. -/
theorem joinDegree_comp_rawBoool (g : Behavior) : JoinDegree 2 (Algebra.comp g rawBoool) := by
  classical
  intro s z hn
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨∅, by simp, by simp, hn⟩
  have hl : ∀ u ∈ (↑s : Set Behavior), u ≤ s.sup id := fun _ hu => Finset.le_sup (f := id) hu
  have hc : ∀ args ∈ (s.sup id).traces, ∃ u ∈ (↑s : Set Behavior), args ∈ u.traces := by
    intro args
    apply Finset.sup_induction (p := fun v : Behavior => args ∈ v.traces → ∃ u ∈ (↑s : Set Behavior),
      args ∈ u.traces)
    · simp [traces_bot]
    · intro a ha b hb
      rw [traces_sup]
      exact fun h => Or.elim h ha hb
    · exact fun b hb h => ⟨b, hb, h⟩
  obtain ⟨a, ha, b, hb, he⟩ := rawBoool_pair_of_cover hs hl hc
  refine ⟨{a, b}, Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb), ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simpa only [Behavior.comp_apply, he, Finset.sup_insert, Finset.sup_singleton, id] using hn

/-- The disambiguated Boolean cast has degree exactly two. -/
theorem boolCast_degree : JoinDegree 2 boolCast ∧ ¬ JoinDegree 1 boolCast := by
  have he : Algebra.comp boolCast rawBoool = boolCast := by
    apply ext
    intro x
    rw [Behavior.comp_apply, boolCast_eq_intersection]
    apply le_antisymm _ (app_mono le_rfl (rawBoool_extensive _))
    exact intersection_le ((app_mono le_rfl (intersection_extensive _ _ _)).trans
      (intersection_left _ _ _)) (intersection_left _ _ _) (intersection_right _ _ _)
  exact ⟨he ▸ joinDegree_comp_rawBoool boolCast,
    fun h => boolCast_not_preservesJoin ((joinDegree_one_iff _).mp h)⟩

end Hstar.Observation.Behavior
