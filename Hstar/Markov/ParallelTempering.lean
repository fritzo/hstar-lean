module

public import Hstar.Markov.SkewBalance

/-!
# Deterministic even–odd replica exchange

Each phase attempts adjacent transpositions with separate Metropolis decisions.
Replicas can have different supports inside a common space.
-/

@[expose] public noncomputable section

namespace Hstar.ParallelTempering

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Independent updates of all replicas. -/
def independent (P : ∀ i, OracleKernel (A i)) : OracleKernel (∀ i, A i) where
  step x y := ∏ i, (P i).step (x i) (y i)
  nonneg _ _ := Finset.prod_nonneg fun i _ => (P i).nonneg ..
  row_sum x := by
    rw [← Fintype.prod_sum (fun i y => (P i).step (x i) y)]
    simp [OracleKernel.row_sum]

variable (R : ∀ i, ReversibleChain (A i))

/-- Independent reference chains for the product law. -/
def joint : ReversibleChain (∀ i, A i) where
  mass x := ∏ i, (R i).mass (x i)
  mass_pos _ := Finset.prod_pos fun i _ => (R i).mass_pos _
  mass_sum := by rw [← Fintype.prod_sum (fun i => (R i).mass)]; simp [ReversibleChain.mass_sum]
  flow x y := ∏ i, (R i).flow (x i) (y i)
  flow_nonneg _ _ := Finset.prod_nonneg fun i _ => (R i).flow_nonneg ..
  flow_symm _ _ := Finset.prod_congr rfl fun i _ => (R i).flow_symm ..
  flow_sum x := by
    rw [← Fintype.prod_sum (fun i => (R i).flow (x i))]
    simp [ReversibleChain.flow_sum]

theorem independent_stationary (P : ∀ i, OracleKernel (A i))
    (h : ∀ i, (P i).IsStationary (R i).mass) :
    (independent P).IsStationary (joint R).mass := by
  funext y
  simp only [OracleKernel.push, joint, independent, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => (R i).mass x * (P i).step x (y i))]
  exact Finset.prod_congr rfl fun i _ => congrFun (h i) _

/-- Projecting to one temperature recovers its specified law. -/
theorem marginal (i : ι) {Y : Type*} (q : A i → Y) (b : Y) :
    ReversibleChain.sumFiber (fun x => q (x i)) (joint R).mass b =
      ReversibleChain.sumFiber q (R i).mass b := by
  classical
  let g : ∀ j, A j → ℝ := Function.update (fun j => (R j).mass) i
    (fun x => if q x = b then (R i).mass x else 0)
  have hi (x) : g i x = if q x = b then (R i).mass x else 0 := by simp [g]
  have hj (j) (h : j ≠ i) : g j = (R j).mass := Function.update_of_ne h _ _
  unfold ReversibleChain.sumFiber
  rw [Finset.sum_filter, Finset.sum_filter]
  trans ∑ x : ∀ j, A j, ∏ j, g j (x j)
  · refine Finset.sum_congr rfl fun x _ => ?_
    change (if q (x i) = b then ∏ j, (R j).mass (x j) else 0) = _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => g j (x j)) (Finset.mem_univ i), hi]
    split
    · congr 1
      exact Finset.prod_congr rfl fun j h => by rw [hj j (Finset.ne_of_mem_erase h)]
    · rw [zero_mul]
  · rw [← Fintype.prod_sum g, Finset.prod_eq_single i]
    · simp only [hi]
    · intro j _ h
      rw [hj j h, (R j).mass_sum]
    · simp

variable {X : Type*} [Fintype X] (C : ReversibleChain X)

/-- Metropolis transition for a deterministic involution. -/
def attempt (s : X → X) (hs : Function.Involutive s) : ReversibleChain X := by
  classical
  let a x := min (C.mass x) (C.mass (s x))
  refine { C with
    flow := fun x y => (if s x = y then a x else 0) +
      if x = y then C.mass x - a x else 0
    flow_nonneg := ?_
    flow_symm := ?_
    flow_sum := ?_ }
  · intro x y
    exact add_nonneg (ite_nonneg (le_min (C.mass_pos _).le (C.mass_pos _).le) le_rfl)
      (ite_nonneg (sub_nonneg.mpr (min_le_left ..)) le_rfl)
  · intro x y
    by_cases e : x = y
    · subst y; rfl
    simp only [ite_eq_right e, ite_eq_right (Ne.symm e), add_zero]
    by_cases h : s x = y
    · subst y; simp [a, hs x, min_comm]
    · have k : s y ≠ x := fun he => h (by rw [← he, hs y])
      rw [ite_eq_right h, ite_eq_right k]
  · intro x
    simp [Finset.sum_add_distrib]


variable {B : Type*} (embed : ∀ i, A i ↪ B)

/-- Swap the encoded states when both are supported at their new positions. -/
def exchange (i j : ι) (x : ∀ k, A k) : ∀ k, A k := by
  classical
  exact if h : ∃ y : ∀ k, A k, ∀ k, embed k (y k) =
      embed (Equiv.swap i j k) (x (Equiv.swap i j k)) then h.choose else x

theorem exchange_eq (i j : ι) (x y : ∀ k, A k)
    (h : ∀ k, embed k (y k) = embed (Equiv.swap i j k) (x (Equiv.swap i j k))) :
    exchange embed i j x = y := by
  classical
  unfold exchange
  have e : ∃ z : ∀ k, A k, ∀ k, embed k (z k) =
      embed (Equiv.swap i j k) (x (Equiv.swap i j k)) := ⟨y, h⟩
  rw [dite_eq_left e]
  funext k
  exact (embed k).injective ((e.choose_spec k).trans (h k).symm)

theorem exchange_invol (i j : ι) : Function.Involutive (exchange embed i j) := by
  classical
  intro x
  by_cases h : ∃ y : ∀ k, A k, ∀ k, embed k (y k) =
      embed (Equiv.swap i j k) (x (Equiv.swap i j k))
  · obtain ⟨y, hy⟩ := h
    rw [exchange_eq embed i j x y hy]
    apply exchange_eq
    intro k
    rw [hy, Equiv.swap_apply_self]
  · have e : exchange embed i j x = x := by simp [exchange, h]
    rw [e, e]

variable {n : ℕ} {D : Fin (n + 1) → Type*} [∀ i, Fintype (D i)]
  (law : ∀ i, ReversibleChain (D i)) (code : ∀ i, D i ↪ B)

/-- A list of lower endpoints specifies a sequence of adjacent attempts. -/
def sweep : List (Fin n) → OracleKernel (∀ i, D i)
  | [] => .deterministic id
  | i :: is => (OracleKernel.ofReversible (attempt (joint law)
      (exchange code i.castSucc i.succ) (exchange_invol code _ _))).seq (sweep is)

theorem sweep_stationary (is : List (Fin n)) :
    (sweep law code is).IsStationary (joint law).mass := by
  induction is with
  | nil =>
    classical
    funext y
    simp [OracleKernel.push, sweep, OracleKernel.deterministic]
  | cons i is ih =>
    exact (OracleKernel.ofReversible_stationary (attempt (joint law)
      (exchange code i.castSucc i.succ) (exchange_invol code _ _))).seq ih

/-- False selects the even matching, true the odd matching. -/
def phase (odd : Bool) : OracleKernel (∀ i, D i) :=
  sweep law code ((List.finRange n).filter fun i => i.val % 2 == odd.toNat)

/-- Run the current matching and toggle the phase. -/
def alternate (P : Bool → OracleKernel X) : OracleKernel (Bool × X) where
  step x y := if y.1 = !x.1 then (P x.1).step x.2 y.2 else 0
  nonneg _ _ := ite_nonneg (OracleKernel.nonneg ..) le_rfl
  row_sum x := by
    cases x with
    | mk b x => cases b <;> simp [Fintype.sum_prod_type, OracleKernel.row_sum]

theorem alternate_stationary (P : Bool → OracleKernel X)
    (h : ∀ b, (P b).IsStationary C.mass) :
    (alternate P).IsStationary (fun y => C.mass y.2 / 2) := by
  funext z
  obtain ⟨b, y⟩ := z
  suffices (P (!b)).push C.mass y / 2 = C.mass y / 2 by
    cases b <;> simpa [OracleKernel.push, alternate, Fintype.sum_prod_type,
      div_mul_eq_mul_div, div_eq_mul_inv, mul_right_comm _ (2 : ℝ)⁻¹, ← Finset.sum_mul] using this
  rw [show (P (!b)).push C.mass = _ from h _]

/-- Uniform phase independent of the replicas. -/
def withPhase : ReversibleChain (Bool × X) := by
  let p (x : Bool × X) := C.mass x.2 / 2
  have ht : ∑ x, p x = 1 := by
    simp [p, Fintype.sum_prod_type, div_eq_mul_inv, ← Finset.sum_mul, C.mass_sum]
  have hp (x) : 0 < p x := half_pos (C.mass_pos _)
  exact ⟨p, fun x y => p x * p y, hp, ht, fun x y => mul_nonneg (hp x).le (hp y).le,
    fun _ _ => mul_comm .., fun _ => by rw [← Finset.mul_sum, ht, mul_one]⟩

theorem phase_marginal {Y : Type*} (q : X → Y) (b : Y) :
    ReversibleChain.sumFiber (fun x => q x.2) (withPhase C).mass b =
      ReversibleChain.sumFiber q C.mass b := by
  classical
  unfold ReversibleChain.sumFiber
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [withPhase, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split <;> ring

/-- One independent local step followed by one matching. -/
def sampler (P : ∀ i, OracleKernel (D i)) :=
  alternate fun b => (independent P).seq (phase law code b)

theorem sampler_stationary (P : ∀ i, OracleKernel (D i))
    (h : ∀ i, (P i).IsStationary (law i).mass) :
    (sampler law code P).IsStationary (fun y => (joint law).mass y.2 / 2) :=
  alternate_stationary (joint law) _ fun _ =>
    (independent_stationary law P h).seq (sweep_stationary law code _)

/-- Ordinary parallel tempering, valid also for repeated inverse temperatures. -/
theorem tempered_stationary (t : Fin (n + 1) → ℝ) (loss : X → ℝ) :
    let T := fun i => C.tilt (t i • loss)
    (sampler T (fun _ => Function.Embedding.refl X)
      (fun i => .ofReversible (T i))).IsStationary (withPhase (joint T)).mass :=
  sampler_stationary _ _ _ fun _ => OracleKernel.ofReversible_stationary _

end Hstar.ParallelTempering
