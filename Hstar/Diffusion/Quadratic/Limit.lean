module

public import Hstar.Diffusion.Quadratic.Resolved
import Hstar.Diffusion.Quadratic.Mass
public import Hstar.Diffusion.Quadratic.Growth
import Hstar.Diffusion.Quadratic.Confinement

/-!
# Atomwise limits from bounds on finite sets
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X : Type}

open Filter Topology

variable (G : Grammar A B) (M : Algebra A B X)

/-- The normalized iterates converge at every atom to the resolved mass. -/
def AtomLimit : Prop :=
  ∀ x, Tendsto (fun n => (evolve G M n).mass x) atTop (𝓝 (lowerMass G M x))

theorem Law.prob_finset (u : Law X) (s : Finset X) :
    u.prob s = ∑ x ∈ s, u.mass x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Law.prob]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, ← ih]
    unfold Law.prob Law.mass
    rw [← Law.expect_add]
    congr 1
    funext y
    by_cases hy : y = x <;> simp [hy, hx]

theorem Law.prob_mono (u : Law X) {s t : Set X} (h : s ⊆ t) : u.prob s ≤ u.prob t := by
  apply u.mono
  intro x
  split
  · next hx => simp [h hx]
  · split <;> simp

theorem atomLimit_of_finite_upper
    (h : ∀ s : Finset X, ∀ b > retention G, ∀ᶠ n in atTop, (evolve G M n).prob s < b) :
    AtomLimit G M := by
  classical
  intro x
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact ((cut_tendsto G M x).eventually (lt_mem_nhds hb)).mono fun n hn =>
      lt_of_lt_of_le hn (cut_atom_le G M n x)
  intro b hb
  let d := (b - lowerMass G M x) / 3
  have hd : 0 < d := by unfold d; linarith
  have hs : Tendsto (fun s : Finset X => ∑ y ∈ s, lowerMass G M y) atTop (𝓝 (retention G)) :=
    lowerMass_hasSum G M
  obtain ⟨s, hx, hsum⟩ := ((eventually_ge_atTop ({x} : Finset X)).and
    (hs.eventually (lt_mem_nhds (show retention G - d < retention G by linarith)))).exists
  have hxs : x ∈ s := hx (Finset.mem_singleton_self x)
  have ht := tendsto_finsetSum (s.erase x) fun y _ => cut_tendsto G M y
  filter_upwards [h s (retention G + d) (by linarith),
    ht.eventually (lt_mem_nhds (show (∑ y ∈ s.erase x, lowerMass G M y) - d <
      ∑ y ∈ s.erase x, lowerMass G M y by linarith))] with n hu hl
  rw [Law.prob_finset, ← Finset.add_sum_erase _ _ hxs] at hu
  change retention G - d < ∑ y ∈ s, lowerMass G M y at hsum
  rw [← Finset.add_sum_erase _ _ hxs] at hsum
  have hh := Finset.sum_le_sum (s := s.erase x) fun y _ => cut_atom_le G M n y
  change (∑ y ∈ s.erase x, lowerMass G M y) - d < ∑ y ∈ s.erase x, cut G M n (atom y) at hl
  unfold d at *
  linarith

theorem atomLimit_of_le (hp : 2 * G.p ≤ 1) : AtomLimit G M := by
  apply atomLimit_of_finite_upper
  intro s b hb
  simp only [retention, hp, ↓reduceIte] at hb
  exact Eventually.of_forall fun n => lt_of_le_of_lt ((evolve G M n).prob_bounds _).2 hb

theorem limit_of_le (hp : 2 * G.p ≤ 1) :
    AtomLimit G M ∧ HasSum (lowerMass G M) 1 :=
  ⟨atomLimit_of_le G M hp, by simpa [retention, hp] using lowerMass_hasSum G M⟩

end Hstar.Diffusion.Quadratic
