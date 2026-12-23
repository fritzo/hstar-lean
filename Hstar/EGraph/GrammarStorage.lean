module

public import Hstar.EGraph.Occupancy
import Hstar.Diffusion.Quadratic.Mass

/-!
# Uniform storage guarantees from grammar probabilities

Nullary names expand to closed terms. Each sampled program contributes
its application subterms inside a fixed workload. A probability lower
bound computed at one cut remains valid for every deeper sampler.
-/

@[expose] public section
noncomputable section
namespace Hstar.EGraph.Occupancy

open Hstar.Diffusion.Quadratic Compression

variable {A X : Type} [DecidableEq X]

def programs (dict : A → Term) : Hstar.Diffusion.Quadratic.Algebra A Unit Term :=
  ⟨dict, fun _ => Term.app⟩

def applications : Term → Work
  | .s | .k | .j => ∅
  | .app f a => insert (f, a) (applications f ∪ applications a)

def requests (w : Work) (t : Term) := w ∩ applications t

theorem within (w : Work) (t : Term) : requests w t ⊆ w := Finset.inter_subset_left

variable (G : Grammar A Unit) (dict : A → Term) (w : Work)

/-- Count the probability of requesting the literal pair, before any merges. -/
def floorMass (k : Nat) (a : Term × Term) :=
  cut G (programs dict) k fun t => if a ∈ applications t then (1 : ℝ) else 0

theorem miss_le (key : Term → X) {k depth : Nat} (hk : k ≤ depth)
    {a : Term × Term} (ha : a ∈ w) :
    miss (evolve G (programs dict) depth) (fun t => keys key (requests w t))
      (Prod.map key key a) ≤ 1 - floorMass G dict k a := by
  let p := evolve G (programs dict) depth
  let hit := fun t => if a ∈ applications t then (1 : ℝ) else 0
  have pos (t : Term) : 0 ≤ hit t := by unfold hit; split <;> simp
  have le : floorMass G dict k a ≤ p.expect hit :=
    (cut_increasing G (programs dict) pos hk).trans (cut_le G (programs dict) depth pos)
  rw [le_sub_iff_add_le]
  refine le_trans (add_le_add_right le _) ?_
  unfold miss
  rw [← Law.expect_add]
  refine le_trans (p.mono ?_) (p.expect_const 1).le
  intro t
  by_cases ht : a ∈ applications t
  · have h : Prod.map key key a ∈ keys key (requests w t) :=
      Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨ha, ht⟩)
    simp [h, hit, ht]
  · simp only [hit, ht, ↓reduceIte, add_zero]
    split <;> simp

theorem uniform_miss (key : Term → X) {k depth : Nat} (hk : k ≤ depth)
    {δ : ℝ} (h : ∀ a ∈ w, δ ≤ floorMass G dict k a) :
    ∀ b ∈ keys key w, miss (evolve G (programs dict) depth)
      (fun t => keys key (requests w t)) b ≤ 1 - δ := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  exact (miss_le G dict w key hk ha).trans (sub_le_sub_left (h a ha) _)

/-- Probability of the specified root tree gives a conservative lower
bound even when the same application occurs inside other queries. -/
theorem root_le (k : Nat) (f a : Term) :
    cut G (programs dict) k (atom (.app f a)) ≤ floorMass G dict k (f, a) := by
  apply cut_mono
  intro t
  by_cases ht : t = .app f a
  · simp [ht, atom, applications]
  · simp only [atom, ht, ↓reduceIte]
    split <;> simp

theorem app_le (k : Nat) (f a : Term) :
    G.p * (cut G (programs dict) k (atom f) * cut G (programs dict) k (atom a)) ≤
      cut G (programs dict) (k + 1) (atom (.app f a)) := by
  rw [cut]
  refine le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr G.valid.2) ?_)
    (mul_le_mul_of_nonneg_left ?_ G.valid.1)
  · exact ((reset G (programs dict)).mass_nonneg _)
  rw [← G.operations.expect_const (cut G (programs dict) k (atom f) *
    cut G (programs dict) k (atom a))]
  apply Law.mono
  intro b
  rw [← cut_mul]
  apply cut_mono
  intro x
  by_cases hx : x = f
  · subst x
    simp only [atom, ↓reduceIte, one_mul]
    apply cut_mono
    intro y
    by_cases hy : y = a <;> simp [programs, atom, hy]
  · rw [show atom f x = 0 by simp [atom, hx], zero_mul]
    exact cut_nonneg _ _ _ fun _ => atom_nonneg _ _

/-- Count production choices in one spelling using the primitive names. -/
def choices : Term → Nat
  | .s | .k | .j => 1
  | .app f a => choices f + choices a + 1

/-- Each primitive has a name with the indicated unconditional probability.
Additional names may denote arbitrary closed programs. -/
structure Floor (b : ℝ) : Prop where
  pos : 0 < b
  app : b ≤ G.p
  primitive : ∀ t : Term, t = .s ∨ t = .k ∨ t = .j →
    ∃ i, dict i = t ∧ b ≤ (1 - G.p) * G.generators.mass i

variable {G dict} {b : ℝ}

theorem Floor.le_one (h : Floor G dict b) : b ≤ 1 := h.app.trans G.valid.2

theorem Floor.leaf (h : Floor G dict b) {t : Term} (ht : t = .s ∨ t = .k ∨ t = .j) :
    b ≤ cut G (programs dict) 1 (atom t) := by
  obtain ⟨i, rfl, hi⟩ := h.primitive t ht
  rw [cut]
  simp only [cut, Law.expect_const, mul_zero, add_zero]
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr G.valid.2))
  unfold reset Law.mass
  rw [Law.expect_map]
  apply Law.mono
  intro j
  by_cases he : j = i
  · simp [he, programs, atom]
  · simp only [he, ↓reduceIte]
    exact atom_nonneg _ _

theorem Floor.tree (h : Floor G dict b) (t : Term) :
    b ^ choices t ≤ cut G (programs dict) (choices t) (atom t) := by
  induction t with
  | s => simpa [choices] using h.leaf (t := .s) (by simp)
  | k => simpa [choices] using h.leaf (t := .k) (by simp)
  | j => simpa [choices] using h.leaf (t := .j) (by simp)
  | app f a hf ha =>
    have h₁ := hf.trans (cut_increasing G (programs dict) (atom_nonneg f)
      (Nat.le_add_right (choices f) (choices a)))
    have h₂ := ha.trans (cut_increasing G (programs dict) (atom_nonneg a)
      (Nat.le_add_left (choices a) (choices f)))
    rw [choices, pow_succ, pow_add, mul_comm]
    have hb := h.pos
    exact (mul_le_mul h.app (mul_le_mul h₁ h₂ (by positivity) ((pow_nonneg hb.le _).trans h₁))
      (by positivity) G.valid.1).trans (app_le G dict _ f a)

theorem Floor.bound (h : Floor G dict b) {k : Nat} (a : Term × Term)
    (ha : choices (.app a.1 a.2) ≤ k) :
    b ^ k ≤ floorMass G dict k a := by
  exact (pow_le_pow_of_le_one h.pos.le h.le_one ha).trans
    (((h.tree _).trans (cut_increasing G (programs dict) (atom_nonneg _) ha)).trans
      (root_le G dict k a.1 a.2))

/-- The chance of missing any requested pair bounds the chance of changing
any statistic of the retained table, simultaneously across all theories. -/
def incomplete (G : Grammar A Unit) (dict : A → Term) (w : Work) (depth n : Nat) : ℝ :=
  expectStream (evolve G (programs dict) depth) n fun qs =>
    if retained (requests w) qs ≠ w then 1 else 0

theorem incomplete_of_miss {depth : Nat} (n : Nat) {r : ℝ}
    (h : ∀ a ∈ w, miss (evolve G (programs dict) depth) (requests w) a ≤ r) :
    incomplete G dict w depth n ≤ w.card * r ^ n := by
  have he (s : Work) : keys id s = s := by
    have hh : Prod.map (id : Term → Term) (id : Term → Term) = id := rfl
    simp [keys, hh]
  have hl (s : Work) (hs : s ⊆ w) (hne : s ≠ w) :
      nodes 0 s id + 1 ≤ nodes 0 w id := by
    change 0 + (keys id s).card + 1 ≤ 0 + (keys id w).card
    rw [he, he, zero_add, zero_add]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hne⟩)
  have hb := rare (evolve G (programs dict) depth) id _ w (within w) 0 n 1 r
    (by simp only [he]; exact h)
    (fun s => s ≠ w) hl
  simpa only [incomplete, he, Nat.cast_one, mul_one] using hb

theorem incomplete_le {k depth : Nat} (hk : k ≤ depth) (n : Nat)
    {δ : ℝ} (h : ∀ a ∈ w, δ ≤ floorMass G dict k a) :
    incomplete G dict w depth n ≤ w.card * (1 - δ) ^ n := by
  apply incomplete_of_miss w
  have hh : Prod.map (id : Term → Term) (id : Term → Term) = id := rfl
  simpa only [keys, hh, Finset.image_id] using uniform_miss G dict w id hk h

theorem Floor.exponential (h : Floor G dict b) {k depth : Nat} (hk : k ≤ depth)
    (size : ∀ a ∈ w, choices (.app a.1 a.2) ≤ k) (n : Nat) :
    incomplete G dict w depth n ≤ w.card * Real.exp (-(n * b ^ k)) := by
  refine (incomplete_le w hk n (fun a ha => h.bound a (size a ha))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← mul_neg, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ h.pos.le h.le_one))
    (by linarith [Real.add_one_le_exp (-(b ^ k))]) _

/-- A sufficient query count for a requested failure tolerance. -/
theorem Floor.budget (h : Floor G dict b) {k depth n : Nat} (hk : k ≤ depth)
    (size : ∀ a ∈ w, choices (.app a.1 a.2) ≤ k) {ε : ℝ} (hε : 0 < ε)
    (budget : Real.log (w.card / ε) / b ^ k ≤ n) :
    incomplete G dict w depth n ≤ ε := by
  refine (h.exponential w hk size n).trans ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm ε,
    ← div_le_iff₀ hε]
  have hl := (div_le_iff₀ (pow_pos h.pos k)).mp budget
  rcases le_or_gt ((w.card : ℝ) / ε) 0 with hz | hp
  · exact hz.trans (Real.exp_pos _).le
  exact (Real.log_le_iff_le_exp hp).mp hl

end Hstar.EGraph.Occupancy
