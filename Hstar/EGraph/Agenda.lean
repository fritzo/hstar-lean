module

public import Hstar.EGraph.Horn
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Scheduling Horn rule instances on newly learned comparisons

Each rule instance subscribes to its distinct premises. A newly inserted
comparison wakes all its subscribers. A round deduplicates their requests
before testing the bodies against the full current table.
-/

@[expose] public section
namespace Hstar.EGraph.Horn

abbrev Task := Rule × Env
abbrev Jobs := Finset Task

def needs (j : Task) := (j.1.body.map (inst j.2)).toFinset

def jobs (u : Finset Term) (rs : Finset Rule) := rs ×ˢ assignments u

def subscribers (pool : Jobs) (p : Term × Term) := pool.filter fun j => p ∈ needs j

def wake (pool : Jobs) (fresh : Table) := fresh.biUnion (subscribers pool)

def process (u : Finset Term) (active : Jobs) (d : Table) :=
  d ∪ ((u ×ˢ u) ∩ active.biUnion fun j => fire d j.1 j.2)

variable {u : Finset Term} {rs : Finset Rule} {d old : Table} {pool : Jobs}

theorem process_mono (sub : pool ⊆ jobs u rs) : process u pool d ⊆ step u rs d := by
  intro p hp
  rcases Finset.mem_union.mp hp with h | h
  · exact Finset.mem_union_left _ h
  obtain ⟨hu, hj⟩ := Finset.mem_inter.mp h
  obtain ⟨j, hm, hf⟩ := Finset.mem_biUnion.mp hj
  obtain ⟨hr, he⟩ := Finset.mem_product.mp (sub hm)
  exact Finset.mem_union_right _ (Finset.mem_inter.mpr
    ⟨hu, Finset.mem_biUnion.mpr ⟨_, hr, Finset.mem_biUnion.mpr ⟨_, he, hf⟩⟩⟩)

theorem process_eq (sub : pool ⊆ jobs u rs)
    (ready : ∀ j ∈ jobs u rs, needs j ⊆ d → j ∈ pool ∨ inst j.2 j.1.head ∉ u ×ˢ u ∨
      inst j.2 j.1.head ∈ d) : process u pool d = step u rs d := by
  apply Finset.Subset.antisymm (process_mono sub)
  intro p hp
  rcases mem_step.mp hp with h | ⟨hu, r, hr, e, he, hb, rfl⟩
  · exact Finset.mem_union_left _ h
  have hn : needs (r, e) ⊆ d := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact hb q hq
  rcases ready (r, e) (Finset.mem_product.mpr ⟨hr, he⟩) hn with h | h | h
  · apply Finset.mem_union_right
    refine Finset.mem_inter.mpr ⟨hu, Finset.mem_biUnion.mpr ⟨_, h, ?_⟩⟩
    have hall : r.body.all (fun p => decide (inst e p ∈ d)) = true :=
      List.all_eq_true.mpr fun q hq => decide_eq_true (hb q hq)
    simp [fire, hall]
  · exact (h hu).elim
  · exact Finset.mem_union_left _ h

theorem delta_step (h : step u rs old ⊆ d) :
    process u (wake (jobs u rs) (d \ old)) d = step u rs d := by
  apply process_eq
  · intro j hj
    obtain ⟨_, _, hm⟩ := Finset.mem_biUnion.mp hj
    exact (Finset.mem_filter.mp hm).1
  intro j hj hn
  by_cases he : needs j ⊆ old
  · right
    apply or_iff_not_imp_left.mpr
    intro hu
    obtain ⟨hr, hs⟩ := Finset.mem_product.mp hj
    exact h (mem_step.mpr (.inr ⟨not_not.mp hu, _, hr, _, hs, fun q hq =>
      he (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩)), rfl⟩))
  · obtain ⟨p, hp, ho⟩ := Finset.not_subset.mp he
    exact .inl (Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_sdiff.mpr ⟨hn hp, ho⟩, Finset.mem_filter.mpr ⟨hj, hp⟩⟩)

def initial (pool : Jobs) := pool.filter fun t => needs t = ∅

def advance (u : Finset Term) (pool : Jobs) (state : Table × Jobs) : Table × Jobs :=
  let next := process u state.2 state.1
  (next, wake pool (next \ state.1))

def schedule (u : Finset Term) (rs : Finset Rule) : Nat → Table × Jobs
  | 0 => (∅, initial (jobs u rs))
  | t + 1 => advance u (jobs u rs) (schedule u rs t)

theorem schedule_eq (u : Finset Term) (rs : Finset Rule) (t : Nat) :
    (schedule u rs t).1 = run u rs t ∧
      process u (schedule u rs t).2 (schedule u rs t).1 = run u rs (t + 1) := by
  induction t with
  | zero =>
    refine ⟨rfl, process_eq (Finset.filter_subset _ _) ?_⟩
    intro j hj hn
    exact .inl (Finset.mem_filter.mpr ⟨hj, Finset.Subset.antisymm hn (Finset.empty_subset _)⟩)
  | succ t ih =>
    simp only [schedule, advance, ih.2]
    rw [ih.1]
    exact ⟨trivial, delta_step (old := run u rs t) (d := run u rs (t + 1)) (by rfl)⟩

def tests (u : Finset Term) (rs : Finset Rule) : Nat → Nat
  | 0 => 0
  | t + 1 => tests u rs t + (schedule u rs t).2.card

theorem charged (u : Finset Term) (rs : Finset Rule) (t : Nat) :
    tests u rs (t + 1) ≤ (initial (jobs u rs)).card +
      ∑ p ∈ run u rs t, (subscribers (jobs u rs) p).card := by
  induction t with
  | zero => simp [tests, schedule, run]
  | succ t ih =>
    rw [tests, schedule]
    simp only [advance, (schedule_eq u rs t).2]
    rw [(schedule_eq u rs t).1]
    have h := Finset.card_biUnion_le (s := run u rs (t + 1) \ run u rs t)
      (t := subscribers (jobs u rs))
    unfold wake
    have hh := Finset.sum_sdiff (f := fun p => (subscribers (jobs u rs) p).card)
      (grows u rs t)
    omega

theorem incidence (pool : Jobs) (d : Table) :
    ∑ p ∈ d, (subscribers pool p).card ≤ ∑ j ∈ pool, j.1.body.length := by
  simp only [subscribers, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.card_filter]
  have h : d.filter (fun p => p ∈ needs j) ⊆ needs j :=
    fun _ hp => (Finset.mem_filter.mp hp).2
  exact (Finset.card_le_card h).trans (by
    unfold needs
    simpa only [List.length_map] using List.toFinset_card_le (j.1.body.map (inst j.2)))

theorem linear_tests (u : Finset Term) (rs : Finset Rule) (t : Nat) :
    tests u rs t ≤ (initial (jobs u rs)).card +
      ∑ j ∈ jobs u rs, j.1.body.length := by
  cases t with
  | zero => exact Nat.zero_le _
  | succ t => exact (charged u rs t).trans (Nat.add_le_add_left (incidence _ _) _)

theorem full_tests (u : Finset Term) (rs : Finset Rule) (t : Nat) :
    tests u rs t ≤ (jobs u rs).card * t := by
  have sub (n : Nat) : (schedule u rs n).2 ⊆ jobs u rs := by
    cases n with
    | zero => exact Finset.filter_subset _ _
    | succ n =>
      intro j hj
      obtain ⟨_, _, hm⟩ := Finset.mem_biUnion.mp hj
      exact (Finset.mem_filter.mp hm).1
  induction t with
  | zero => simp [tests]
  | succ t ih =>
    rw [tests, Nat.mul_succ]
    exact Nat.add_le_add ih (Finset.card_le_card (sub t))

theorem process_union (u : Finset Term) (d : Table) (a b : Jobs) :
    process u (a ∪ b) d = process u a d ∪ process u b d := by
  ext p
  simp only [process, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion]
  grind

/-- With an index from comparisons to subscribers, the number of body
tests over the entire run is cubic in the working set for a fixed theory.
This counts activations, not index construction or retrieval time. -/
theorem cubic_tests (u : Finset Term) (rs : Finset Rule) (t width : Nat)
    (bound : ∀ r ∈ rs, r.body.length ≤ width) :
    tests u rs t ≤ rs.card * u.card ^ 3 * (1 + width) := by
  have h₀ : (initial (jobs u rs)).card ≤ (jobs u rs).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have h₁ : (∑ j ∈ jobs u rs, j.1.body.length) ≤ (jobs u rs).card * width := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj => bound _ (Finset.mem_product.mp hj).1
  refine (linear_tests u rs t).trans ((Nat.add_le_add h₀ h₁).trans ?_)
  rw [jobs, scan_count, Nat.mul_add, Nat.mul_one]

end Hstar.EGraph.Horn
