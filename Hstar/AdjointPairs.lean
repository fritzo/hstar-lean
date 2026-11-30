module

public import Hstar.GeneratedPairs
public import Mathlib.Order.GaloisConnection.Defs
import Hstar.Div
import Hstar.Semi.Candidate
import Mathlib.Order.BoundedOrder.Lattice

/-!
# Maximal admissible partners from adjunctions

Most elementary generators are adjoint pairs, which gives completeness
cases rather than just soundness: fixing either component, their partner
is the greatest admissible one. This covers whole Church pairs, not merely
a bounded sample of observations.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

open scoped Algebra

theorem pair_mono {r t r' t' : Behavior} (hr : r ≤ r') (ht : t ≤ t') :
    Algebra.pair r t ≤ Algebra.pair r' t' :=
  app_mono (app_mono le_rfl hr) ht

theorem galois_of_admissible_unit {r t : Behavior} (hadm : Algebra.Admissible r t)
    (hunit : ∀ x, x ≤ app t (app r x)) : GaloisConnection (app r) (app t) := by
  intro x y
  constructor
  · intro h
    exact (hunit x).trans (app_mono le_rfl h)
  · intro h
    exact (app_mono le_rfl h).trans ((Algebra.admissible_iff r t).mp hadm y)

theorem galois_admissible {r t : Behavior} (h : GaloisConnection (app r) (app t)) :
    Algebra.Admissible r t :=
  (Algebra.admissible_iff r t).mpr (fun x => (h (app t x) x).mpr le_rfl)

theorem galois_comp {r t r' t' : Behavior}
    (h : GaloisConnection (app r) (app t)) (h' : GaloisConnection (app r') (app t')) :
    GaloisConnection (app (Algebra.comp r r')) (app (Algebra.comp t' t)) := by
  intro x y
  rw [comp_apply, comp_apply]
  exact (h (app r' x) y).trans (h' x (app t y))

theorem galois_post {r t : Behavior} (h : GaloisConnection (app r) (app t)) :
    GaloisConnection (app (app (Algebra.denote .b) r)) (app (app (Algebra.denote .b) t)) := by
  apply galois_of_admissible_unit (Algebra.admissible_post (galois_admissible h))
  intro f
  apply Algebra.le_of_app_le
  intro x
  change f ⬝ x ≤ Algebra.denote .b ⬝ t ⬝ (Algebra.denote .b ⬝ r ⬝ f) ⬝ x
  simp only [Algebra.b_apply]
  exact (h (app f x) (app r (app f x))).mp le_rfl

theorem galois_pre {r t : Behavior} (h : GaloisConnection (app r) (app t)) :
    GaloisConnection (app (app (Algebra.denote .cb) t)) (app (app (Algebra.denote .cb) r)) := by
  apply galois_of_admissible_unit (Algebra.admissible_pre (galois_admissible h))
  intro f
  apply Algebra.le_of_app_le
  intro x
  change f ⬝ x ≤ Algebra.denote .cb ⬝ r ⬝ (Algebra.denote .cb ⬝ t ⬝ f) ⬝ x
  simp only [Algebra.cb_apply]
  exact app_mono le_rfl ((h x (app r x)).mp le_rfl)

/-- An adjoint retraction is the greatest admissible partner of its section. -/
theorem admissible_galois_left_iff {r₀ t₀ : Behavior}
    (hgal : GaloisConnection (app r₀) (app t₀)) (r : Behavior) :
    Algebra.Admissible r t₀ ↔ r ≤ r₀ := by
  constructor
  · intro h
    apply Algebra.le_of_app_le
    intro x
    change app r x ≤ app r₀ x
    have hunit : x ≤ app t₀ (app r₀ x) := (hgal x (app r₀ x)).mp le_rfl
    exact (app_mono le_rfl hunit).trans ((Algebra.admissible_iff r t₀).mp h (app r₀ x))
  · intro h
    apply (Algebra.admissible_iff r t₀).mpr
    intro x
    exact (app_mono h le_rfl).trans ((hgal (app t₀ x) x).mpr le_rfl)

/-- An adjoint section is the greatest admissible partner of its retraction. -/
theorem admissible_galois_right_iff {r₀ t₀ : Behavior}
    (hgal : GaloisConnection (app r₀) (app t₀)) (t : Behavior) :
    Algebra.Admissible r₀ t ↔ t ≤ t₀ := by
  constructor
  · intro h
    apply Algebra.le_of_app_le
    intro x
    exact (hgal (app t x) x).mp ((Algebra.admissible_iff r₀ t).mp h x)
  · intro h
    apply (Algebra.admissible_iff r₀ t).mpr
    intro x
    exact (app_mono le_rfl (app_mono h le_rfl)).trans ((hgal (app t₀ x) x).mpr le_rfl)

theorem le_raise_lower (f : Behavior) : f ≤ app raise (app lower f) := by
  apply Algebra.le_of_app_le
  intro x
  change app f x ≤ app (app raise (app lower f)) x
  rw [show app (app raise (app lower f)) x = app lower f from k_apply _ _, lower_apply]
  exact app_mono le_rfl _root_.le_top

theorem lower_raise_galois : GaloisConnection (app lower) (app raise) :=
  galois_of_admissible_unit lower_raise_pair.le le_raise_lower

theorem le_pull_push (f : Behavior) : f ≤ app pull (app push f) := by
  apply Algebra.le_of_app_le
  intro x
  change app f x ≤ app (app pull (app push f)) x
  rw [pull_apply, sup_app, k_apply]
  rcases div_range x with hx | hx
  · have hxbot : x = ⊥ := ((le_div x).trans_eq hx).antisymm _root_.bot_le
    subst x
    rw [push_apply, div_bot, sup_bot_eq]
  · rw [hx, sup_top_eq]
    exact _root_.le_top

theorem push_pull_galois : GaloisConnection (app push) (app pull) :=
  galois_of_admissible_unit push_pull_pair.le le_pull_push

theorem le_join_copy (f : Behavior) :
    f ≤ app (Algebra.denote .joinArgs) (app (Algebra.denote .w) f) := by
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro y
  change f ⬝ x ⬝ y ≤ Algebra.denote .joinArgs ⬝ (Algebra.denote .w ⬝ f) ⬝ x ⬝ y
  simp only [Algebra.joinArgs_apply, Algebra.w_apply]
  exact Algebra.app_mono (Algebra.app_mono le_rfl le_sup_left) le_sup_right

theorem copy_join_galois :
    GaloisConnection (app (Algebra.denote .w)) (app (Algebra.denote .joinArgs)) :=
  galois_of_admissible_unit Algebra.admissible_copy_join le_join_copy

theorem identity_galois : GaloisConnection (app (Algebra.denote .identity))
    (app (Algebra.denote .identity)) := by
  intro x y
  rw [identity_apply, identity_apply]

theorem exchange_galois :
    GaloisConnection (app (Algebra.denote .c)) (app (Algebra.denote .c)) := by
  apply galois_of_admissible_unit Algebra.admissible_exchange
  intro x
  have he := congrArg (fun f : Behavior => app f x) (Algebra.comp_exchange_exchange (D := Behavior))
  rw [comp_apply, identity_apply] at he
  exact he.symm.le

theorem safety_generated : GeneratedPair ((⊥ : Behavior), ⊤) := by
  rw [← denote_bottom, ← denote_top]
  apply GeneratedPair.seed
  simp only [pairSeeds, Term.pairSeeds, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false]
  exact Or.inr (Or.inl trivial)

theorem strictness_generated : GeneratedPair (div, (⊥ : Behavior)) := by
  rw [← denote_div, ← denote_bottom]
  apply GeneratedPair.seed
  simp only [pairSeeds, Term.pairSeeds, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false]
  exact Or.inr (Or.inr (Or.inl trivial))

theorem safety_galois : GaloisConnection (app (⊥ : Behavior)) (app ⊤) := by
  apply galois_of_admissible_unit safety_generated.admissible
  intro x
  rw [top_apply]
  exact _root_.le_top

/-- DIV is the greatest strict definable function. -/
theorem le_div_iff_strict (f : Behavior) : f ≤ div ↔ app f ⊥ = ⊥ := by
  constructor
  · intro h
    exact ((app_mono h le_rfl).trans_eq div_bot).antisymm _root_.bot_le
  · intro h
    apply Algebra.le_of_app_le
    intro x
    change app f x ≤ app div x
    rcases div_range x with hx | hx
    · have hxbot : x = ⊥ := ((le_div x).trans_eq hx).antisymm _root_.bot_le
      subst x
      rw [h, div_bot]
    · rw [hx]
      exact _root_.le_top

theorem strictness_not_galois : ¬ GaloisConnection (app div) (app (⊥ : Behavior)) := by
  intro h
  have hx := (h ⊤ ⊤).mp _root_.le_top
  rw [bot_apply] at hx
  exact not_le_of_gt bot_lt_top hx

theorem admissible_pair_le_generated_of_section {r₀ t₀ r : Behavior}
    (hp : GeneratedPair (r₀, t₀)) (hgal : GaloisConnection (app r₀) (app t₀))
    (h : Algebra.Admissible r t₀) : Algebra.pair r t₀ ≤ generatedPairs :=
  (pair_mono ((admissible_galois_left_iff hgal r).mp h) le_rfl).trans hp.le_generatedPairs

theorem admissible_pair_le_generated_of_retraction {r₀ t₀ t : Behavior}
    (hp : GeneratedPair (r₀, t₀)) (hgal : GaloisConnection (app r₀) (app t₀))
    (h : Algebra.Admissible r₀ t) : Algebra.pair r₀ t ≤ generatedPairs :=
  (pair_mono le_rfl ((admissible_galois_right_iff hgal t).mp h)).trans hp.le_generatedPairs

theorem admissible_raise_pair_le_generated {r : Behavior} (h : Algebra.Admissible r raise) :
    Algebra.pair r raise ≤ generatedPairs :=
  admissible_pair_le_generated_of_section lower_raise_generated lower_raise_galois h

theorem admissible_lower_pair_le_generated {t : Behavior} (h : Algebra.Admissible lower t) :
    Algebra.pair lower t ≤ generatedPairs :=
  admissible_pair_le_generated_of_retraction lower_raise_generated lower_raise_galois h

theorem admissible_pull_pair_le_generated {r : Behavior} (h : Algebra.Admissible r pull) :
    Algebra.pair r pull ≤ generatedPairs :=
  admissible_pair_le_generated_of_section push_pull_generated push_pull_galois h

theorem admissible_push_pair_le_generated {t : Behavior} (h : Algebra.Admissible push t) :
    Algebra.pair push t ≤ generatedPairs :=
  admissible_pair_le_generated_of_retraction push_pull_generated push_pull_galois h

theorem admissible_bot_section_le_generated {r : Behavior} (h : Algebra.Admissible r ⊥) :
    Algebra.pair r ⊥ ≤ generatedPairs :=
  (pair_mono ((le_div_iff_strict r).mpr (admissible_strict h)) le_rfl).trans
    strictness_generated.le_generatedPairs

theorem admissible_top_section_le_generated {r : Behavior} (h : Algebra.Admissible r ⊤) :
    Algebra.pair r ⊤ ≤ generatedPairs :=
  admissible_pair_le_generated_of_section safety_generated safety_galois h

theorem bot_retraction_pair_le_generated (t : Behavior) : Algebra.pair ⊥ t ≤ generatedPairs :=
  (pair_mono le_rfl _root_.le_top).trans safety_generated.le_generatedPairs

end Hstar.Observation.Behavior
