module

public import Hstar.Diffusion.Quadratic.Predicate
public import Hstar.Diffusion.Quadratic.HornLimit
import Hstar.Diffusion.Quadratic.Absorption
import Hstar.Diffusion.Quadratic.Mass
import Hstar.Diffusion.Quadratic.Confinement

/-!
# Certifying finite-entropy limits from probabilities of erasing predicates
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

open Filter Topology

namespace PredicateTable

variable {A B X I : Type} {M : Algebra A B X} (T : PredicateTable M I)
  (G : Grammar A B) (l r : B → I)

/-- Each label selects two events. Membership on the specified side makes
the opposite input irrelevant, even if the result depends on this input. -/
structure Erasers : Prop where
  left : ∀ b x, x ∈ T.event (l b) → ∀ y z, M.op b x y = M.op b x z
  right : ∀ b y, y ∈ T.event (r b) → ∀ x z, M.op b x y = M.op b z y

def rate (v : I → ℝ) : ℝ :=
  G.p * (2 - G.operations.expect (fun b => v (l b)) - G.operations.expect (fun b => v (r b)))

theorem rate_antitone : Antitone (rate G l r) := by
  intro v u h
  apply mul_le_mul_of_nonneg_left _ G.valid.1
  exact sub_le_sub (sub_le_sub_left (Law.mono _ fun b => h (l b)) _)
    (Law.mono _ fun b => h (r b))

theorem rate_iter (seed : I → ℝ) : Antitone (fun k => rate G l r (T.iter G seed k)) :=
  (rate_antitone G l r).comp_monotone (T.iter_mono G seed)

variable {T G l r} {v : I → ℝ} {N : ℕ}

theorem Floors.le_one (h : T.Floors G N v) (i : I) : v i ≤ 1 :=
  ((h i).2 N le_rfl).trans (Law.prob_bounds _ _).2

theorem Floors.rate_nonneg (h : T.Floors G N v) (l r : B → I) : 0 ≤ rate G l r v := by
  have hu (s : B → I) : G.operations.expect (fun b => v (s b)) ≤ 1 :=
    (Law.mono _ fun b => h.le_one (s b)).trans_eq (Law.expect_const _ _)
  exact mul_nonneg G.valid.1 (by linarith [hu l, hu r])

theorem survival (h : T.Floors G N v) (s : B → I) (n : ℕ) (hn : N ≤ n) :
    G.operations.expect (fun b => (evolve G M n).prob {x | x ∉ T.event (s b)}) +
      G.operations.expect (fun b => v (s b)) ≤ 1 := by
  classical
  let u := evolve G M n
  rw [← Law.expect_add, ← G.operations.expect_const 1]
  apply Law.mono; intro b
  refine (add_le_add le_rfl ((h (s b)).2 n hn)).trans ?_
  unfold Law.prob
  rw [← Law.expect_add, ← u.expect_const 1]
  apply Law.mono; intro x
  by_cases hx : x ∈ T.event (s b) <;> simp [hx]

def Erasers.control (e : T.Erasers l r) (h : T.Floors G N v) :
    ErasureControl G M N (rate G l r v) where
  keepL b y := y ∉ T.event (r b)
  keepR b x := x ∉ T.event (l b)
  eraseL b y hy := e.right b y (not_not.mp hy)
  eraseR b x hx := e.left b x (not_not.mp hx)
  rate n hn m hm := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by
      linarith only [survival h r n hn, survival h l m hm]) G.valid.1

/-- Ignore a left eraser whose certified probability is zero. This provides
the positive lower bound needed where both sides erase simultaneously. -/
theorem Erasers.bounded [Finite B] (e : T.Erasers l r) (h : T.Floors G N v)
    (hp : 0 < G.p) (hl : G.p < 1) (hs : rate G l r v < 1) :
    BoundedEntropy G M := by
  classical
  let S : Set ℝ := insert 1 ((Set.range (fun b => v (l b))) ∩ Set.Ioi 0)
  have hf : S.Finite := ((Set.finite_range _).inter_of_left _).insert _
  obtain ⟨c, hc, hmin⟩ := Set.exists_min_image S id hf ⟨1, .inl rfl⟩
  have hc0 : 0 < c := by
    rcases hc with h' | h'
    · exact h'.symm ▸ zero_lt_one
    · exact h'.2
  let L := fun b => {x | 0 < v (l b) ∧ x ∈ T.event (l b)}
  have hm (b : B) (n : ℕ) (hn : N ≤ n) : v (l b) ≤ (evolve G M n).prob (L b) := by
    by_cases hb : 0 < v (l b)
    · simpa [L, hb] using (h (l b)).2 n hn
    exact (le_of_not_gt hb).trans (Law.prob_bounds _ _).1
  exact twoSidedErasing_boundedEntropy G M hp hl L (fun b => T.event (r b))
    (fun b x hx => e.left b x hx.2) e.right hc0 (hmin 1 (.inl rfl))
    (N := N) (mL := G.operations.expect fun b => v (l b))
    (mR := G.operations.expect fun b => v (r b))
    (fun n hn => Law.mono _ fun b => hm b n hn)
    (fun n hn => Law.mono _ fun b => (h (r b)).2 n hn)
    (fun n hn b _ _ hx _ => le_trans (hmin _ (.inr ⟨⟨b, rfl⟩, hx.1⟩)) (hm b n hn)) hs

/-- End-to-end geometric convergence and finite Shannon entropy from a
finite forward pass. No injectivity or generation assumption on the algebra. -/
theorem Erasers.certify [Finite B] (e : T.Erasers l r) (h : T.Floors G N v)
    (k : ℕ) (hp : 0 < G.p) (hl : G.p < 1) (hs : rate G l r (T.iter G v k) < 1) :
    BoundedEntropy G M ∧
    ∃ μ : X → ℝ, (∀ x, Tendsto (fun n => (evolve G M n).mass x) atTop (𝓝 (μ x))) ∧
      HasSum μ 1 ∧ FiniteEntropy μ := by
  have hv := T.iter_sound G h k
  have hb := e.bounded hv hp hl hs
  obtain ⟨μ, hμ, hsum⟩ := (e.control hv).limit (hv.rate_nonneg l r) hs
  exact ⟨hb, μ, hμ, hsum, finiteEntropy_of_tendsto hμ hb⟩

end PredicateTable

end Hstar.Diffusion.Quadratic
