module

public import Hstar.Diffusion.Quadratic.EGraphCertificate
import Hstar.Diffusion.Quadratic.Mass
import Hstar.Diffusion.Quadratic.Confinement
import Hstar.Diffusion.Quadratic.HornTight
import Hstar.Diffusion.Quadratic.Limit

/-!
# Forward bounds for finite families of semantic predicates
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X I E : Type}

/-- A finite expression over predicate indices. Products and independent unions
always use opposite children. Overlapping alternative proofs combine by maximum. -/
inductive Gate (I : Type) where
  | miss
  | all
  | left (i : I)
  | right (j : I)
  | both (i j : I)
  | either (i j : I)
  | best (s t : Gate I)
  | disjoint (s t : Gate I)

namespace Gate

def eval (v : I → ℝ) : Gate I → ℝ
  | .miss => 0
  | .all => 1
  | .left i | .right i => v i
  | .both i j => v i * v j
  | .either i j => 1 - (1 - v i) * (1 - v j)
  | .best s t => max (eval v s) (eval v t)
  | .disjoint s t => eval v s + eval v t

def hits (P : I → Set X) : Gate I → X → X → Prop
  | .miss, _, _ => False
  | .all, _, _ => True
  | .left i, x, _ => x ∈ P i
  | .right j, _, y => y ∈ P j
  | .both i j, x, y => x ∈ P i ∧ y ∈ P j
  | .either i j, x, y => x ∈ P i ∨ y ∈ P j
  | .best s t, x, y | .disjoint s t, x, y => hits P s x y ∨ hits P t x y

/-- Distinct labels are insufficient evidence for disjointness on a quotient. -/
def valid (P : I → Set X) : Gate I → Prop
  | .disjoint s t => valid P s ∧ valid P t ∧ ∀ x y, hits P s x y → ¬ hits P t x y
  | .best s t => valid P s ∧ valid P t
  | _ => True

theorem mono {v w : I → ℝ} (hv : ∀ i, 0 ≤ v i) (h : v ≤ w) (hw : ∀ i, w i ≤ 1)
    (g : Gate I) : eval v g ≤ eval w g := by
  induction g with
  | miss | all => exact le_rfl
  | left i | right i => exact h i
  | both i j => exact mul_le_mul (h i) (h j) (hv _) ((hv _).trans (h _))
  | either i j =>
    exact sub_le_sub_left (mul_le_mul (sub_le_sub_left (h i) _) (sub_le_sub_left (h j) _)
      (sub_nonneg.mpr (hw j)) (sub_nonneg.mpr ((h i).trans (hw i)))) _
  | best _ _ hs ht => exact max_le_max hs ht
  | disjoint _ _ hs ht => exact add_le_add hs ht

open Classical in
private theorem union_prob (u : Law X) (s t : Set X) :
    u.expect (fun x => u.expect fun y => if x ∈ s ∨ y ∈ t then 1 else 0) =
      1 - (1 - u.prob s) * (1 - u.prob t) := by
  have h (x : X) : u.expect (fun y => if x ∈ s ∨ y ∈ t then 1 else 0) =
      u.prob t + (1 - u.prob t) * (if x ∈ s then 1 else 0) := by
    by_cases hx : x ∈ s <;> simp [hx, Law.prob]
  simp only [h, Law.expect_add, Law.expect_const, Law.scale]
  unfold Law.prob
  ring

open Classical in
theorem sound (P : I → Set X) (u : Law X) (g : Gate I) (hg : valid P g) :
    eval (fun i => u.prob (P i)) g ≤
      u.expect (fun x => u.expect fun y => if hits P g x y then 1 else 0) := by
  induction g with
  | miss | all => simp [eval, hits]
  | left i =>
    apply Law.mono; intro x
    by_cases hx : x ∈ P i <;> simp [hits, hx]
  | right j =>
    rw [← u.expect_const (eval _ _)]
    apply Law.mono; intro x; apply Law.mono; intro y
    by_cases hy : y ∈ P j <;> simp [hits, hy]
  | both i j =>
    have h (x : X) : u.expect (fun y => if x ∈ P i ∧ y ∈ P j then 1 else 0) =
        u.prob (P j) * (if x ∈ P i then 1 else 0) := by
      by_cases hx : x ∈ P i <;> simp [hx, Law.prob]
    rw [eval, mul_comm]
    unfold Law.prob
    rw [← Law.scale]
    apply Law.mono; intro x
    refine (h x).symm.le.trans ?_
    apply Law.mono; intro y
    by_cases hx : x ∈ P i <;> by_cases hy : y ∈ P j <;> simp [hits, hx, hy]
  | either i j =>
    refine (union_prob u (P i) (P j)).symm.le.trans ?_
    apply Law.mono; intro x; apply Law.mono; intro y
    by_cases hx : x ∈ P i <;> by_cases hy : y ∈ P j <;> simp [hits, hx, hy]
  | best s t hs ht =>
    refine max_le ((hs hg.1).trans ?_) ((ht hg.2).trans ?_) <;>
      apply Law.mono <;> intro x <;> apply Law.mono <;> intro y <;>
      by_cases h : hits P s x y <;> by_cases h' : hits P t x y <;> simp [hits, h, h']
  | disjoint s t hs ht =>
    refine (add_le_add (hs hg.1) (ht hg.2.1)).trans ?_
    rw [← Law.expect_add]
    apply Law.mono; intro x; rw [← Law.expect_add]; apply Law.mono; intro y
    by_cases h : hits P s x y
    · simp [hits, h, hg.2.2 x y h]
    · simp [hits, h]

end Gate

/-- The same compiled rules can be reused for different grammar weights. -/
structure PredicateTable (M : Algebra A B X) (I : Type) where
  event : I → Set X
  gen : I → A → Bool
  rule : I → B → Gate I
  gen_sound : ∀ i a, gen i a → M.gen a ∈ event i
  valid : ∀ i b, (rule i b).valid event
  sound : ∀ i b x y, (rule i b).hits event x y → M.op b x y ∈ event i

namespace PredicateTable

variable {M : Algebra A B X} (T : PredicateTable M I) (G : Grammar A B)

def update (v : I → ℝ) (i : I) : ℝ :=
  (1-G.p) * G.generators.expect (fun a => if T.gen i a then 1 else 0) +
    G.p * G.operations.expect (fun b => Gate.eval v (T.rule i b))

/-- A seed can include independent lower bounds from a graph. Each round
retains all earlier bounds, increasing the time from which they hold. -/
def iter (seed : I → ℝ) : ℕ → I → ℝ
  | 0 => seed
  | n+1 => fun i => max (iter seed n i) (T.update G (iter seed n) i)

def Floors (N : ℕ) (v : I → ℝ) : Prop :=
  ∀ i, 0 ≤ v i ∧ ∀ n ≥ N, v i ≤ (evolve G M n).prob (T.event i)

theorem zero : T.Floors G 0 (fun _ => 0) :=
  fun _ => ⟨le_rfl, fun _ _ => (Law.prob_bounds _ _).1⟩

theorem graph [Fintype E] (D : EGraph M E) (N : ℕ) (s : I → Finset E)
    (h : ∀ i, ∀ e ∈ s i, D.val e ∈ T.event i) :
    T.Floors G N (fun i => ∑ e ∈ s i, D.iter G N e) := by
  intro i
  refine ⟨Finset.sum_nonneg fun e _ => D.iter_nonneg _ _ _, fun n hn =>
    (D.iter_subset_le_prob G (s i) hn).trans (Law.prob_mono _ ?_)⟩
  rintro _ ⟨e, he, _, rfl⟩
  exact h i e he

theorem iter_mono (seed : I → ℝ) : Monotone (T.iter G seed) :=
  monotone_nat_of_le_succ fun _ _ => le_max_left _ _

theorem iter_sound {seed : I → ℝ} {N : ℕ} (h : T.Floors G N seed) (k : ℕ) :
    T.Floors G (N+k) (T.iter G seed k) := by
  classical
  induction k with
  | zero => exact h
  | succ k ih =>
    intro i
    refine ⟨(ih i).1.trans (le_max_left _ _), ?_⟩
    rintro (_ | n) hn
    · omega
    refine max_le ((ih i).2 _ (by omega)) ?_
    rw [evolve, Law.prob, expect_step]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr G.valid.2)
      apply Law.mono; intro a
      split
      · next ha => simp [T.gen_sound i a ha]
      · split <;> simp
    apply mul_le_mul_of_nonneg_left _ G.valid.1
    apply Law.mono; intro b
    let u := evolve G M n
    refine (Gate.mono (fun j => (ih j).1) (w := fun j => u.prob (T.event j))
      (fun j => (ih j).2 n (by omega)) (fun _ => (Law.prob_bounds _ _).2) _).trans ?_
    refine (Gate.sound T.event u _ (T.valid i b)).trans ?_
    apply Law.mono; intro x; apply Law.mono; intro y
    split
    · next hh => simp [T.sound i b x y hh]
    · split <;> simp

end PredicateTable

end Hstar.Diffusion.Quadratic
