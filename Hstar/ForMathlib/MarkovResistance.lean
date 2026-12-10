module

public import Hstar.ForMathlib.MarkovHitting
import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Order.BourbakiWitt
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Capacity and effective resistance of finite reversible chains

Capacity minimizes Dirichlet energy over fixed boundary potentials.
Harmonic potentials certify equality in both the potential and the
unit-flow variational problems.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Hstar.ReversibleChain

variable {α β : Type*} [Fintype α] [Fintype β] (C : ReversibleChain α)

/-- A potential equal to one on the source and zero on the sink. -/
def HasBoundary (source sink : Set α) (v : α → ℝ) : Prop :=
  (∀ x ∈ source, v x = 1) ∧ (∀ x ∈ sink, v x = 0)

/-- The potential agrees with its one-step average at each state in the set. -/
def IsHarmonicOn (states : Set α) (h : α → ℝ) : Prop :=
  ∀ x ∈ states, h x = ∑ y, C.kernel x y * h y

/-- A boundary potential harmonic off the electrodes. -/
def IsEquilibrium (source sink : Set α) (v : α → ℝ) : Prop :=
  HasBoundary source sink v ∧ C.IsHarmonicOn (source ∪ sink)ᶜ v

noncomputable def capacity (source sink : Set α) : ℝ :=
  sInf {r | ∃ v, HasBoundary source sink v ∧ C.dirichlet v v = r}

/-- Zero capacity is assigned infinite resistance. -/
noncomputable def effectiveResistance (source sink : Set α) : ℝ≥0∞ :=
  (ENNReal.ofReal (C.capacity source sink))⁻¹

private theorem capacity_bddBelow (source sink : Set α) :
    BddBelow {r | ∃ v, HasBoundary source sink v ∧ C.dirichlet v v = r} :=
  ⟨0, by rintro r ⟨v, _, rfl⟩; exact C.dirichlet_nonneg v⟩

theorem capacity_le {source sink : Set α} {v : α → ℝ} (h : HasBoundary source sink v) :
    C.capacity source sink ≤ C.dirichlet v v :=
  csInf_le (C.capacity_bddBelow source sink) ⟨v, h, rfl⟩

/-- The raw committor is energy-orthogonal to any perturbation that vanishes
on the two boundaries. -/
theorem dirichlet_eq_zero_of_equilibrium {A B : Set α} {h g : α → ℝ} (hh : C.IsEquilibrium A B h)
    (hg : ∀ x ∈ A ∪ B, g x = 0) : C.dirichlet h g = 0 := by
  rw [C.dirichlet_eq_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x ∈ A ∪ B
  · rw [hg x hx, mul_zero]
  · rw [hh.2 x hx, sub_self, mul_zero, zero_mul]

/-- A harmonic boundary potential minimizes Dirichlet energy. -/
theorem capacity_eq_of_equilibrium {A B : Set α} {u : α → ℝ} (hu : C.IsEquilibrium A B u) :
    C.capacity A B = C.dirichlet u u := by
  refine le_antisymm (C.capacity_le hu.1) (le_csInf ⟨_, u, hu.1, rfl⟩ ?_)
  rintro _ ⟨v, hv, rfl⟩
  have cross : C.dirichlet u (v - u) = 0 := by
    apply C.dirichlet_eq_zero_of_equilibrium hu
    intro x hx
    have agree : v x = u x := hx.elim (fun h => (hv.1 x h).trans (hu.1.1 x h).symm)
      (fun h => (hv.2 x h).trans (hu.1.2 x h).symm)
    exact sub_eq_zero.mpr agree
  have identity := C.dirichlet_sub_right u v u
  rw [cross] at identity
  have bound := C.dirichlet_nonneg (v - u)
  rw [C.dirichlet_sub_left, C.dirichlet_sub_right, C.dirichlet_sub_right, C.dirichlet_symm v u,
    show C.dirichlet u v - C.dirichlet u u = 0 by rwa [C.dirichlet_sub_right] at cross] at bound
  linarith

/-- Disjoint electrodes admit a harmonic potential taking values in the
unit interval. Minimize on the compact box and replace one unrestricted
coordinate by its one-step average. -/
theorem exists_equilibrium {A B : Set α} (disjoint : Disjoint A B) :
    ∃ u, C.IsEquilibrium A B u ∧ ∀ x, u x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  let allowed (x : α) : Set ℝ := if x ∈ A then {1} else if x ∈ B then {0} else Set.Icc 0 1
  let box := Set.univ.pi allowed
  have compact : IsCompact box := isCompact_univ_pi fun x => by
    unfold allowed
    split_ifs
    · exact isCompact_singleton
    · exact isCompact_singleton
    · exact isCompact_Icc
  have inhabit : box.Nonempty := by
    refine ⟨fun x => if x ∈ A then 1 else 0, fun x _ => ?_⟩
    unfold allowed
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> simp [a, b]
  have energy : Continuous (fun u : α → ℝ => C.dirichlet u u) := by
    unfold dirichlet
    fun_prop
  obtain ⟨u, inBox, minimal⟩ := compact.exists_isMinOn inhabit energy.continuousOn
  have face (x : α) : u x ∈ allowed x := inBox x trivial
  have boundary : HasBoundary A B u := by
    constructor
    · intro x hx
      simpa only [allowed, ite_eq_left hx, Set.mem_singleton_iff] using face x
    · intro x hx
      have other : x ∉ A := fun h => Set.disjoint_left.mp disjoint h hx
      simpa only [allowed, ite_eq_right other, ite_eq_left hx, Set.mem_singleton_iff] using face x
  have range (x : α) : u x ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases a : x ∈ A
    · simp [boundary.1 x a]
    · by_cases b : x ∈ B
      · simp [boundary.2 x b]
      · simpa only [allowed, ite_eq_right a, ite_eq_right b] using face x
  refine ⟨u, ⟨boundary, ?_⟩, range⟩
  intro x hx
  let m : ℝ := ∑ y, C.kernel x y * u y
  have mRange : m ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg (fun y _ => mul_nonneg (C.kernel_nonneg x y) (range y).1), ?_⟩
    calc
      _ ≤ ∑ y, C.kernel x y := Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (C.kernel_nonneg x y) (range y).2
      _ = _ := C.kernel_sum x
  let w := Function.update u x m
  have new : w ∈ box := by
    intro y _
    by_cases eq : y = x
    · subst y
      have ha : x ∉ A := fun h => hx (Or.inl h)
      have hb : x ∉ B := fun h => hx (Or.inr h)
      simpa only [w, Function.update_self, allowed, ite_eq_right ha, ite_eq_right hb] using mRange
    · simpa only [w, Function.update_of_ne eq] using face y
  let g := w - u
  let d := m - u x
  have center : g x = d := by simp [g, w, d]
  have elsewhere (y : α) (ne : y ≠ x) : g y = 0 := by simp [g, w, ne]
  have cross : C.dirichlet u g = -C.mass x * d ^ 2 := by
    rw [C.dirichlet_eq_sum, Finset.sum_eq_single x]
    · rw [center]
      change C.mass x * (u x - m) * d = _
      dsimp [d]
      ring
    · intro y _ ne
      rw [elsewhere y ne, mul_zero]
    · simp
  have energyG : C.dirichlet g g ≤ C.mass x * d ^ 2 := by
    rw [C.dirichlet_eq_sum, Finset.sum_eq_single x]
    · have sum : ∑ y, C.kernel x y * g y = C.kernel x x * d := by
        rw [Finset.sum_eq_single x, center]
        · intro y _ ne
          rw [elsewhere y ne, mul_zero]
        · simp
      rw [sum, center]
      have nonneg := mul_nonneg (mul_nonneg (C.mass_pos x).le (C.kernel_nonneg x x)) (sq_nonneg d)
      nlinarith only [nonneg]
    · intro y _ ne
      rw [elsewhere y ne, mul_zero]
    · simp
  have expansion : C.dirichlet w w = C.dirichlet u u + 2 * C.dirichlet u g + C.dirichlet g g := by
    have lin := C.dirichlet_sub_right u w u
    have expand := C.dirichlet_sub_left w u (w - u)
    rw [C.dirichlet_sub_right w w u, C.dirichlet_sub_right u w u, C.dirichlet_symm w u] at expand
    change C.dirichlet u g = _ at lin
    change C.dirichlet g g = _ at expand
    linarith
  have minval : C.dirichlet u u ≤ C.dirichlet w w := minimal new
  rw [expansion, cross] at minval
  by_contra different
  have d_pos : 0 < C.mass x * d ^ 2 :=
    mul_pos (C.mass_pos x) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm different)))
  linarith

/-- Shorting vertices by a quotient can only increase capacity. The boundary
sets on the raw space are the full inverse images of the quotient sets. -/
theorem capacity_le_quotient (q : α → β) (hq : Function.Surjective q)
    {A B : Set β} (disjoint : Disjoint A B) :
    C.capacity (q ⁻¹' A) (q ⁻¹' B) ≤ (C.quotient q hq).capacity A B := by
  classical
  let v (x : β) : ℝ := if x ∈ A then 1 else 0
  have boundary : HasBoundary A B v :=
    ⟨fun x hx => ite_eq_left hx, fun x hx => ite_eq_right (fun h => Set.disjoint_left.mp disjoint h hx)⟩
  refine le_csInf ⟨_, v, boundary, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [C.quotient_dirichlet]
  exact C.capacity_le ⟨fun x hx => hw.1 (q x) hx, fun x hx => hw.2 (q x) hx⟩

theorem effectiveResistance_quotient_le (q : α → β) (hq : Function.Surjective q)
    {A B : Set β} (disjoint : Disjoint A B) :
    (C.quotient q hq).effectiveResistance A B ≤ C.effectiveResistance (q ⁻¹' A) (q ⁻¹' B) :=
  ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (C.capacity_le_quotient q hq disjoint))

/-- Outgoing net current at a vertex. -/
def divergence (F : α → α → ℝ) (x : α) : ℝ := ∑ y, F x y

/-- A current has value one from source to sink, with no current on missing
edges and zero divergence away from the two boundaries. -/
def IsUnitFlow (A B : Set α) (F : α → α → ℝ) : Prop := by
  classical
  exact (∀ x y, F x y = -F y x) ∧ (∀ x y, C.flow x y = 0 → F x y = 0) ∧
    (∀ x ∉ A ∪ B, divergence F x = 0) ∧
      ∑ x ∈ Finset.univ.filter (fun x => x ∈ A), divergence F x = 1

/-- Dissipation sums over both orientations and divides by two. -/
noncomputable def currentEnergy (F : α → α → ℝ) : ℝ :=
  (∑ x, ∑ y, F x y ^ 2 / C.flow x y) / 2

theorem pair_current_eq_divergence (F : α → α → ℝ) (skew : ∀ x y, F x y = -F y x) (v : α → ℝ) :
    (∑ x, ∑ y, F x y * (v x - v y)) / 2 = ∑ x, divergence F x * v x := by
  have swap : (∑ x, ∑ y, F x y * v y) = -(∑ x, ∑ y, F x y * v x) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [skew y x, neg_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, swap, divergence, Finset.sum_mul]
  ring

private theorem unit_pair {A B : Set α} {F : α → α → ℝ} (hF : C.IsUnitFlow A B F)
    {v : α → ℝ} (boundary : HasBoundary A B v) :
    (∑ x, ∑ y, F x y * (v x - v y)) / 2 = 1 := by
  classical
  rw [pair_current_eq_divergence F hF.1, ← hF.2.2.2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ A
  · simp only [boundary.1 x hx, mul_one, ite_eq_left hx]
  · by_cases hy : x ∈ B
    · simp only [boundary.2 x hy, mul_zero, ite_eq_right hx]
    · simp only [hF.2.2.1 x (fun h => h.elim hx hy), zero_mul, ite_self]

/-- Unit-flow bound for any admissible potential, by weighted Cauchy–Schwarz. -/
theorem one_le_currentEnergy_mul_dirichlet {A B : Set α} {F : α → α → ℝ} (hF : C.IsUnitFlow A B F)
    {v : α → ℝ} (boundary : HasBoundary A B v) :
    1 ≤ C.currentEnergy F * C.dirichlet v v := by
  let f (p : α × α) := F p.1 p.2 ^ 2 / C.flow p.1 p.2
  let g (p : α × α) := C.flow p.1 p.2 * ((v p.1 - v p.2) * (v p.1 - v p.2))
  let cross (p : α × α) := F p.1 p.2 * (v p.1 - v p.2)
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := f) (g := g) (r := cross)
    (fun p _ => div_nonneg (sq_nonneg _) (C.flow_nonneg _ _))
    (fun p _ => mul_nonneg (C.flow_nonneg _ _) (mul_self_nonneg _))
    (fun p _ => by
      by_cases z : C.flow p.1 p.2 = 0
      · simp [f, g, cross, z, hF.2.1 _ _ z]
      · dsimp [f, g, cross]
        field_simp [z]
        apply le_of_eq
        ring)
  simp only [Fintype.sum_prod_type, f, g, cross] at cs
  unfold currentEnergy dirichlet
  nlinarith only [cs, C.unit_pair hF boundary]

/-- Current induced by a potential difference across each edge. -/
noncomputable def gradientCurrent (v : α → ℝ) (x y : α) : ℝ :=
  C.flow x y * (v x - v y)

theorem gradientCurrent_pair (v w : α → ℝ) :
    ∑ x, divergence (C.gradientCurrent v) x * w x = C.dirichlet v w := by
  rw [← pair_current_eq_divergence (C.gradientCurrent v) (fun x y => by
    unfold gradientCurrent
    rw [C.flow_symm x y]
    ring)]
  simp only [dirichlet, gradientCurrent, mul_assoc]

theorem divergence_gradientCurrent (v : α → ℝ) (x : α) :
    divergence (C.gradientCurrent v) x = C.mass x * (v x - ∑ y, C.kernel x y * v y) := by
  simp only [divergence, gradientCurrent, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, C.flow_sum, Finset.mul_sum, ← mul_assoc, C.mass_mul_kernel]

/-- A positive-energy equilibrium gives the minimizing unit current. -/
theorem thomson_of_equilibrium {A B : Set α} {v : α → ℝ}
    (h : C.IsEquilibrium A B v) (pos : 0 < C.dirichlet v v) :
    ∃ F, C.IsUnitFlow A B F ∧ C.currentEnergy F = (C.capacity A B)⁻¹ ∧
      ∀ F', C.IsUnitFlow A B F' → C.currentEnergy F ≤ C.currentEnergy F' := by
  classical
  let d := C.dirichlet v v
  let F (x y : α) := C.gradientCurrent v x y / d
  have div (x : α) : divergence F x = divergence (C.gradientCurrent v) x / d := by
    simp only [divergence, F, Finset.sum_div]
  have harmonic (x : α) (hx : x ∉ A ∪ B) : divergence (C.gradientCurrent v) x = 0 := by
    rw [C.divergence_gradientCurrent, h.2 x hx]
    ring
  have source : ∑ x ∈ Finset.univ.filter (fun x => x ∈ A), divergence (C.gradientCurrent v) x = d := by
    change _ = C.dirichlet v v
    rw [← C.gradientCurrent_pair v v, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ A
    · simp only [ite_eq_left hx, h.1.1 x hx, mul_one]
    · by_cases hy : x ∈ B
      · simp only [ite_eq_right hx, h.1.2 x hy, mul_zero]
      · simp only [ite_eq_right hx, harmonic x (fun k => k.elim hx hy), zero_mul]
  have unit : C.IsUnitFlow A B F := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      dsimp [F, gradientCurrent]
      rw [C.flow_symm x y]
      ring
    · intro x y z
      simp [F, gradientCurrent, z]
    · intro x hx
      rw [div, harmonic x hx, zero_div]
    · simp_rw [div, ← Finset.sum_div]
      rw [source, div_self pos.ne']
  have energy : C.currentEnergy F = d⁻¹ := by
    have point (x y : α) : F x y ^ 2 / C.flow x y =
        (C.flow x y * ((v x - v y) * (v x - v y))) / d ^ 2 := by
      by_cases z : C.flow x y = 0
      · simp [F, gradientCurrent, z]
      · dsimp [F, gradientCurrent]
        field_simp [z, pos.ne']
    simp only [currentEnergy, point, ← Finset.sum_div]
    rw [div_right_comm]
    change d / d ^ 2 = d⁻¹
    field_simp [pos.ne']
  refine ⟨F, unit, by rw [energy, C.capacity_eq_of_equilibrium h], fun F' hF' => ?_⟩
  rw [energy]
  exact (inv_le_iff_one_le_mul₀ pos).mpr (by simpa [mul_comm] using C.one_le_currentEnergy_mul_dirichlet hF' h.1)

/-- The hitting time from a single source is the mean equilibrium potential
divided by capacity, hence at most reciprocal capacity if the potential is
bounded by one. Both equations are explicit hypotheses. -/
theorem hitting_eq_mean_div_capacity {B : Set α} {s : α} {v h : α → ℝ}
    (eq : C.IsEquilibrium {s} B v) (hit : C.IsHittingSolution B h)
    (pos : 0 < C.dirichlet v v) :
    h s = C.mean v / C.capacity {s} B := by
  rw [C.capacity_eq_of_equilibrium eq]
  apply (eq_div_iff pos.ne').mpr
  rw [← C.dirichlet_eq_mean_of_hitting hit eq.1.2, C.dirichlet_symm h v, ← C.gradientCurrent_pair v h]
  classical
  have collapse (f : α → ℝ) (boundary : ∀ x ∈ B, f x = 0) :
      ∑ x, divergence (C.gradientCurrent v) x * f x =
        divergence (C.gradientCurrent v) s * f s := by
    rw [Finset.sum_eq_single s]
    · intro x _ ne
      by_cases hx : x ∈ B
      · rw [boundary x hx, mul_zero]
      · rw [C.divergence_gradientCurrent, eq.2 x (fun k => k.elim (fun e => ne e) hx), sub_self, mul_zero, zero_mul]
    · simp
  have source := collapse v eq.1.2
  rw [C.gradientCurrent_pair, eq.1.1 s (Set.mem_singleton s), mul_one] at source
  rw [collapse h hit.1, ← source, mul_comm]

/-- Thomson's principle for a pair of electrodes of positive capacity. -/
theorem thomson {A B : Set α} (disjoint : Disjoint A B) (pos : 0 < C.capacity A B) :
    ∃ F, C.IsUnitFlow A B F ∧ C.currentEnergy F = (C.capacity A B)⁻¹ ∧
      ∀ F', C.IsUnitFlow A B F' → C.currentEnergy F ≤ C.currentEnergy F' := by
  obtain ⟨v, eq, _⟩ := C.exists_equilibrium disjoint
  rw [C.capacity_eq_of_equilibrium eq] at pos
  exact C.thomson_of_equilibrium eq pos

/-- A point-to-set mean hitting time is bounded by reciprocal capacity
for a stationary law of total mass one. -/
theorem hitting_le_inv_capacity {B : Set α} {s : α} {h : α → ℝ}
    (outside : s ∉ B) (hit : C.IsHittingSolution B h) (cap : 0 < C.capacity {s} B) :
    h s ≤ (C.capacity {s} B)⁻¹ := by
  have disjoint : Disjoint ({s} : Set α) B := by
    rw [Set.disjoint_singleton_left]
    exact outside
  obtain ⟨v, eq, bounds⟩ := C.exists_equilibrium disjoint
  have energy : 0 < C.dirichlet v v := C.capacity_eq_of_equilibrium eq ▸ cap
  rw [C.hitting_eq_mean_div_capacity eq hit energy, ← one_div]
  apply div_le_div_of_nonneg_right _ cap.le
  rw [← C.mass_sum, mean]
  exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (C.mass_pos x).le (bounds x).2

/-- The two first-hit means between distinct vertices add to reciprocal
capacity, in the convention of unit total stationary mass. -/
theorem commute_eq_inv_capacity {s t : α} (different : s ≠ t) {hToS hToT : α → ℝ}
    (hitS : C.IsHittingSolution {s} hToS) (hitT : C.IsHittingSolution {t} hToT)
    (cap : 0 < C.capacity {s} {t}) :
    hToT s + hToS t = (C.capacity {s} {t})⁻¹ := by
  have disjoint : Disjoint ({s} : Set α) {t} := by
    rw [Set.disjoint_singleton_left, Set.mem_singleton_iff]
    exact different
  obtain ⟨u, eq, _⟩ := C.exists_equilibrium disjoint
  let v (x : α) := 1 - u x
  have reversed : C.IsEquilibrium {t} {s} v := by
    refine ⟨⟨fun x hx => by simp [v, eq.1.2 x hx], fun x hx => by simp [v, eq.1.1 x hx]⟩, ?_⟩
    intro x hx
    have outside : x ∉ ({s} : Set α) ∪ {t} := by rwa [Set.union_comm]
    simp only [v, mul_sub, mul_one, Finset.sum_sub_distrib, C.kernel_sum, ← eq.2 x outside]
  have energy : C.dirichlet v v = C.dirichlet u u := by
    unfold dirichlet
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    dsimp [v]
    ring
  have same : C.capacity {t} {s} = C.capacity {s} {t} := by
    rw [C.capacity_eq_of_equilibrium reversed, C.capacity_eq_of_equilibrium eq, energy]
  have posU : 0 < C.dirichlet u u := C.capacity_eq_of_equilibrium eq ▸ cap
  have posV : 0 < C.dirichlet v v := energy.symm ▸ posU
  have sum : C.mean u + C.mean v = 1 := by
    simp [mean, v, mul_sub, Finset.sum_sub_distrib, C.mass_sum]
  rw [C.hitting_eq_mean_div_capacity eq hitT posU, C.hitting_eq_mean_div_capacity reversed hitS posV,
    same, ← add_div, sum, one_div]

end Hstar.ReversibleChain
