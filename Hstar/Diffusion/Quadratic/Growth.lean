module

public import Hstar.Diffusion.Quadratic.Evolution
import Hstar.Diffusion.Quadratic.Quotient
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite balls, confinement and tightness
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A B X Y : Type}

variable (M : Algebra A B X)

/-- A certificate for an expression with exactly the indicated number of leaves. -/
inductive Builds : X → ℕ → Prop
  | gen (a : A) : Builds (M.gen a) 1
  | op (b : B) {x y : X} {i j : ℕ} (hx : Builds x i) (hy : Builds y j) :
      Builds (M.op b x y) (i + j)

theorem Builds.pos {x : X} {n : ℕ} (h : Builds M x n) : 0 < n := by
  induction h with
  | gen => exact Nat.zero_lt_one
  | op _ _ _ ih _ => exact Nat.add_pos_left ih _

def ball (r : ℕ) : Set X := {x | ∃ n ≤ r, Builds M x n}

theorem ball_finite [Finite A] [Finite B] (r : ℕ) : (ball M r).Finite := by
  induction r with
  | zero =>
    apply Set.finite_empty.subset
    rintro x ⟨n, hn, h⟩
    exact (Nat.not_lt_of_ge hn (h.pos M)).elim
  | succ r ih =>
    have h : (Set.range M.gen ∪ ⋃ b : B, ⋃ x ∈ ball M r, M.op b x '' ball M r).Finite :=
      (Set.finite_range _).union (Set.finite_iUnion fun b =>
        ih.biUnion fun x _ => ih.image (M.op b x))
    apply h.subset
    rintro z ⟨n, hn, hz⟩
    cases hz with
    | gen a => exact Or.inl ⟨a, rfl⟩
    | @op b x y i j hx hy =>
      have hi := hx.pos M
      have hj := hy.pos M
      exact Or.inr (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion₂.mpr
        ⟨x, ⟨i, by omega, hx⟩, y, ⟨j, by omega, hy⟩, rfl⟩⟩)

def Generated : Prop := ∀ x, ∃ n, Builds M x n

open Classical in
def minSize (h : Generated M) (x : X) : ℕ := Nat.find (h x)

theorem mem_ball_iff (h : Generated M) (x : X) (r : ℕ) :
    x ∈ ball M r ↔ minSize M h x ≤ r := by
  classical
  exact ⟨fun ⟨_, hn, hx⟩ => (Nat.find_min' (h x) hx).trans hn,
    fun hr => ⟨_, hr, Nat.find_spec (h x)⟩⟩

open Classical in
def Law.prob (u : Law X) (s : Set X) : ℝ := u.expect fun x => if x ∈ s then 1 else 0

variable {M} {N : Algebra A B Y} (q : Hom M N)

include q in
theorem map_ball {x : X} {r : ℕ} (h : x ∈ ball M r) :
    q.toFun x ∈ ball N r := by
  obtain ⟨n, hn, hx⟩ := h
  refine ⟨n, hn, ?_⟩
  clear hn
  induction hx with
  | gen a => rw [q.gen]; exact .gen a
  | op b _ _ ih jh => rw [q.op]; exact .op b ih jh

variable (G : Grammar A B)

include q in
theorem prob_ball_le (n r : ℕ) :
    (evolve G M n).prob (ball M r) ≤ (evolve G N n).prob (ball N r) := by
  rw [← map_evolve G q]
  unfold Law.prob
  rw [Law.expect_map]
  apply Law.mono
  intro x
  by_cases h : x ∈ ball M r
  · simp [h, map_ball q h]
  · simp only [h, ↓reduceIte]
    split <;> simp

/-- Uniform confinement in the leaf-count balls. -/
def Tight (M : Algebra A B X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℕ, ∀ n : ℕ, 1 - ε ≤ (evolve G M n).prob (ball M r)

include q in
theorem tight_of_hom (h : Tight G M) : Tight G N := by
  intro ε hε
  obtain ⟨r, hr⟩ := h ε hε
  exact ⟨r, fun n => (hr n).trans (prob_ball_le q G n r)⟩

/-- In particular every finite generated quotient confines the dynamics for every grammar. -/
theorem tight_finite [Finite X] (h : Generated M) : Tight G M := by
  obtain ⟨r, hr⟩ := (Set.finite_range (minSize M h)).bddAbove
  have hall : ∀ x, x ∈ ball M r := fun x =>
    (mem_ball_iff M h x r).mpr (hr (Set.mem_range_self x))
  intro ε hε
  refine ⟨r, fun n => ?_⟩
  simpa [Law.prob, hall] using hε.le

end Hstar.Diffusion.Quadratic
