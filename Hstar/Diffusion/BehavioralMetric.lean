module

public import Hstar.Behavior
public import Hstar.Diffusion.PCFG
import Hstar.ZeroCompositeDensity

/-!
# Behavioral distance from closed left-hand-side probes

A closed program probes its argument by termination. The distribution of
probes is the normalized probabilistic context-free grammar on raw terms.
We retain both directions of disagreement so the observational order can
be recovered from the distance.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

/-- A closed left-hand-side probe succeeds by convergence on its argument. -/
def lhsAccepts (c : Term) (x : Behavior) : Prop :=
  app (Algebra.denote c) x ≠ ⊥

theorem lhsAccepts_mono (c : Term) : Monotone (fun x => lhsAccepts c x) := by
  intro x y h hx hb
  apply hx
  have le := app_mono (le_refl (Algebra.denote c : Behavior)) h
  rw [hb] at le
  exact le.antisymm _root_.bot_le

theorem le_iff_lhsAccepts (x y : Behavior) :
    x ≤ y ↔ ∀ c, lhsAccepts c x → lhsAccepts c y := by
  refine ⟨fun h c => lhsAccepts_mono c h, fun h => (traces_le_iff x y).mp ?_⟩
  intro args hx
  obtain ⟨c, hc⟩ := exists_term (stackMap (args.map ofCode))
  have eq (z : Behavior) : lhsAccepts c z ↔ args ∈ z.traces := by
    rw [lhsAccepts, hc, stackMap_apply, trace_iff_applyList_ne_bot]
  exact (eq y).mp (h c ((eq x).mpr hx))

theorem exists_lhs_separator {x y : Behavior} (h : ¬ x ≤ y) :
    ∃ c, lhsAccepts c x ∧ ¬ lhsAccepts c y := by
  classical
  simpa only [le_iff_lhsAccepts, not_forall, not_imp, exists_prop] using h

end Hstar.Observation.Behavior

namespace Hstar.Diffusion.GrammarWeights

open Observation.Behavior

variable (G : GrammarWeights)

/-- The mass of a predicate on closed probes. -/
noncomputable def probeMass (P : Term → Prop) : ℝ :=
  open scoped Classical in
  ∑' c, if P c then G.infiniteMass c else 0

/-- Directional disagreement: the mass of probes true on the first behavior only. -/
noncomputable def directedDist (x y : Observation.Behavior) : ℝ :=
  G.probeMass (fun c => lhsAccepts c x ∧ ¬ lhsAccepts c y)

/-- Symmetric disagreement under the grammar's prior on closed probes. -/
noncomputable def behavioralDist (x y : Observation.Behavior) : ℝ :=
  G.directedDist x y + G.directedDist y x

variable {G}
variable (critical : 4 * G.app * G.leafWeight ≤ 1)
include critical

theorem infiniteMass_pos (c : Term) : 0 < G.infiniteMass c :=
  div_pos (G.weight_pos c) (G.totalWeight_pos critical)

theorem summable_probeMass (P : Term → Prop) :
    open scoped Classical in
    Summable (fun c => if P c then G.infiniteMass c else 0) := by
  classical
  refine Summable.of_nonneg_of_le (fun c => ?_) (fun c => ?_) (G.summable_infiniteMass critical)
  · split <;> simp [(G.infiniteMass_pos critical c).le]
  · split <;> simp [(G.infiniteMass_pos critical c).le]

theorem probeMass_mono {P Q : Term → Prop} (h : ∀ c, P c → Q c) :
    G.probeMass P ≤ G.probeMass Q := by
  classical
  exact (G.summable_probeMass critical P).tsum_le_tsum (fun c => by
    by_cases hp : P c
    · simp [hp, h c hp]
    · simp [hp, apply_ite (fun x : ℝ => 0 ≤ x), (G.infiniteMass_pos critical c).le])
    (G.summable_probeMass critical Q)

theorem probeMass_ge_of_mem {P : Term → Prop} {c : Term} (h : P c) :
    G.infiniteMass c ≤ G.probeMass P := by
  classical
  simpa only [probeMass, ite_eq_left h] using (G.summable_probeMass critical P).le_tsum c
    (fun i _ => by split <;> simp [(G.infiniteMass_pos critical i).le])

theorem probeMass_le_add {P Q R : Term → Prop} (h : ∀ c, P c → Q c ∨ R c) :
    G.probeMass P ≤ G.probeMass Q + G.probeMass R := by
  classical
  simp only [probeMass]
  rw [← Summable.tsum_add (G.summable_probeMass critical Q)
    (G.summable_probeMass critical R)]
  apply (G.summable_probeMass critical P).tsum_le_tsum _ <|
    (G.summable_probeMass critical Q).add (G.summable_probeMass critical R)
  intro c
  have hn := (G.infiniteMass_pos critical c).le
  by_cases hp : P c
  · rcases h c hp with hq | hr
    · by_cases hr : R c <;> simp [hp, hq, hr, hn]
    · by_cases hq : Q c <;> simp [hp, hq, hr, hn]
  · by_cases hq : Q c <;> by_cases hr : R c <;> simp [hp, hq, hr, hn]

theorem probeMass_add_of_disjoint {P Q : Term → Prop} (h : ∀ c, ¬ (P c ∧ Q c)) :
    G.probeMass (fun c => P c ∨ Q c) = G.probeMass P + G.probeMass Q := by
  classical
  simp only [probeMass]
  rw [← Summable.tsum_add (G.summable_probeMass critical P)
    (G.summable_probeMass critical Q)]
  congr 1
  funext c
  by_cases hp : P c <;> by_cases hq : Q c <;> simp_all

omit critical in
theorem directedDist_eq_zero_of_le {x y : Observation.Behavior} (h : x ≤ y) :
    G.directedDist x y = 0 := by
  classical
  have hn (c : Term) : ¬ (lhsAccepts c x ∧ ¬ lhsAccepts c y) :=
    fun hc => hc.2 (lhsAccepts_mono c h hc.1)
  simp [directedDist, probeMass, hn]

theorem directedDist_eq_zero_iff (x y : Observation.Behavior) :
    G.directedDist x y = 0 ↔ x ≤ y := by
  refine ⟨fun h => ?_, G.directedDist_eq_zero_of_le⟩
  by_contra hn
  obtain ⟨c, hc⟩ := exists_lhs_separator hn
  exact (G.infiniteMass_pos critical c).not_ge (h ▸ G.probeMass_ge_of_mem (P := _) critical hc)

theorem behavioralDist_eq_probeMass (x y : Observation.Behavior) :
    G.behavioralDist x y = G.probeMass (fun c => ¬ (lhsAccepts c x ↔ lhsAccepts c y)) := by
  classical
  rw [behavioralDist, directedDist, directedDist, ← G.probeMass_add_of_disjoint critical]
  · congr 1
    funext c
    apply propext
    tauto
  · intro c
    tauto

theorem behavioralDist_ge_of_separator {x y : Observation.Behavior} {c : Term}
    (h : ¬ (lhsAccepts c x ↔ lhsAccepts c y)) :
    G.infiniteMass c ≤ G.behavioralDist x y := by
  rw [G.behavioralDist_eq_probeMass critical]
  exact G.probeMass_ge_of_mem critical h

theorem behavioralDist_le_one (x y : Observation.Behavior) : G.behavioralDist x y ≤ 1 := by
  rw [G.behavioralDist_eq_probeMass critical, ← G.infiniteMass_sum critical]
  apply le_trans (G.probeMass_mono critical (Q := fun _ => True) (fun _ _ => trivial))
  simp [probeMass]

/-- The bottom and top behaviors realize the diameter. A probe that
distinguishes any two behaviors also distinguishes these extremes. -/
theorem behavioralDist_le_extremes (x y : Observation.Behavior) :
    G.behavioralDist x y ≤ G.behavioralDist ⊥ (Top.top : Observation.Behavior) := by
  classical
  simp only [G.behavioralDist_eq_probeMass critical]
  apply G.probeMass_mono critical
  intro c hxy h
  exact hxy ⟨fun hx => lhsAccepts_mono c bot_le (h.mpr (lhsAccepts_mono c le_top hx)),
    fun hy => lhsAccepts_mono c bot_le (h.mpr (lhsAccepts_mono c le_top hy))⟩

/-- The prior determines a metric on the concrete observation quotient. -/
@[instance_reducible]
noncomputable def behavioralMetric : MetricSpace Observation.Behavior where
  dist := G.behavioralDist
  dist_self x := by simp [behavioralDist, G.directedDist_eq_zero_of_le (le_refl x)]
  dist_comm x y := add_comm (G.directedDist x y) (G.directedDist y x)
  dist_triangle x y z := by
    classical
    simp only [G.behavioralDist_eq_probeMass critical]
    apply G.probeMass_le_add critical
    intro c
    tauto
  eq_of_dist_eq_zero {x y} h := by
    by_contra hn
    have apart : ¬ x ≤ y ∨ ¬ y ≤ x := by
      by_contra! hh
      exact hn (le_antisymm hh.1 hh.2)
    obtain ⟨c, hc⟩ : ∃ c, ¬ (lhsAccepts c x ↔ lhsAccepts c y) := by
      rcases apart with hxy | hyx
      · obtain ⟨c, hc⟩ := exists_lhs_separator hxy
        exact ⟨c, fun h => hc.2 (h.mp hc.1)⟩
      · obtain ⟨c, hc⟩ := exists_lhs_separator hyx
        exact ⟨c, fun h => hc.2 (h.mpr hc.1)⟩
    exact (G.infiniteMass_pos critical c).not_ge (h ▸ G.behavioralDist_ge_of_separator critical hc)

/-- Along an increasing chain the loss of missing observations telescopes exactly. -/
theorem behavioralDist_add_of_le {x z target : Observation.Behavior}
    (hxz : x ≤ z) (hzt : z ≤ target) :
    G.behavioralDist x target = G.behavioralDist z target + G.directedDist z x := by
  classical
  simp only [behavioralDist, G.directedDist_eq_zero_of_le (hxz.trans hzt),
    G.directedDist_eq_zero_of_le hzt, zero_add]
  unfold directedDist
  rw [← G.probeMass_add_of_disjoint (P := fun c => lhsAccepts c target ∧ ¬ lhsAccepts c z)
    (Q := fun c => lhsAccepts c z ∧ ¬ lhsAccepts c x) critical]
  · congr 1
    funext c
    apply propext
    have a := lhsAccepts_mono c hxz
    have b := lhsAccepts_mono c hzt
    tauto
  · intro c
    tauto

/-- A join patch below its target retains every old observation and covers at least
the probes on which the patch alone succeeds and the old behavior fails. -/
theorem behavioralDist_sup_le {x u target : Observation.Behavior}
    (hx : x ≤ target) (hu : u ≤ target) :
    G.behavioralDist (x ⊔ u) target ≤ G.behavioralDist x target - G.directedDist u x := by
  rw [G.behavioralDist_add_of_le critical le_sup_left (sup_le hx hu)]
  have cover : G.directedDist u x ≤ G.directedDist (x ⊔ u) x :=
    G.probeMass_mono critical (fun c h => ⟨lhsAccepts_mono c le_sup_right h.1, h.2⟩)
  linarith

end Hstar.Diffusion.GrammarWeights
