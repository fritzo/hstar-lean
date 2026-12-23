module

public import Hstar.EGraph.Agenda
public import Hstar.EGraph.Checkpoint

/-!
# Saturation by workers reading stale finite comparison tables

One event merges a worker's consequences into the persistent table.
Reads may omit facts and need not be linearly ordered. Overlapping tasks
and duplicate deliveries are allowed.
-/

@[expose] public section
namespace Hstar.EGraph.Horn

open Compression

structure History (u : Finset Term) (rs : Finset Rule) where
  table : Nat → Table
  active : Nat → Jobs
  snapshot : Nat → Table
  start : table 0 = ∅
  known : ∀ t, snapshot t ⊆ table t
  allowed : ∀ t, active t ⊆ jobs u rs
  merge : ∀ t, table (t + 1) = table t ∪ process u (active t) (snapshot t)

namespace History

variable {u : Finset Term} {rs : Finset Rule} (H : History u rs)

theorem grows : Monotone H.table := by
  apply monotone_nat_of_le_succ
  intro t
  rw [H.merge]
  exact Finset.subset_union_left

theorem upper (t : Nat) : H.table t ⊆ closure u rs := by
  induction t with
  | zero => rw [H.start]; exact Finset.empty_subset _
  | succ t ih =>
    rw [H.merge]
    refine Finset.union_subset ih (Finset.Subset.trans (process_mono (H.allowed t)) ?_)
    exact Finset.Subset.trans
      (step_mono (by rfl) (by rfl) (Finset.Subset.trans (H.known t) ih)) (fixed u rs).le

theorem sound (hr : ∀ r ∈ rs, r.Sound) (t : Nat) : ∀ p ∈ H.table t, Valid p :=
  fun _ hp => run_sound hr _ _ (H.upper t hp)

/-- All enabled instances whose conclusions were still missing at the
start get a worker with the needed premises before the end. -/
def CoveredBy (start stop : Nat) : Prop :=
  start ≤ stop ∧ ∀ j ∈ jobs u rs, needs j ⊆ H.table start →
    inst j.2 j.1.head ∈ u ×ˢ u → inst j.2 j.1.head ∉ H.table start →
    ∃ t < stop, start ≤ t ∧ j ∈ H.active t ∧ needs j ⊆ H.snapshot t

theorem advances {s t : Nat} (hc : H.CoveredBy s t) :
    step u rs (H.table s) ⊆ H.table t := by
  intro p hp
  rcases mem_step.mp hp with h | ⟨hu, r, hr, e, he, hb, rfl⟩
  · exact H.grows hc.1 h
  by_cases h : inst e r.head ∈ H.table s
  · exact H.grows hc.1 h
  have hn : needs (r, e) ⊆ H.table s := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact hb q hq
  obtain ⟨i, hi, _, ha, hs⟩ :=
    hc.2 (r, e) (Finset.mem_product.mpr ⟨hr, he⟩) hn hu h
  apply H.grows (show i + 1 ≤ t from hi)
  rw [H.merge]
  apply Finset.mem_union_right
  apply Finset.mem_union_right
  refine Finset.mem_inter.mpr ⟨hu, Finset.mem_biUnion.mpr ⟨_, ha, ?_⟩⟩
  have hall : r.body.all (fun q => decide (inst e q ∈ H.snapshot i)) = true :=
    List.all_eq_true.mpr fun q hq => decide_eq_true
      (hs (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩)))
  simp [fire, hall]

theorem catches_up {clock : Nat → Nat}
    (hc : ∀ n, H.CoveredBy (clock n) (clock (n + 1))) (n : Nat) :
    run u rs n ⊆ H.table (clock n) := by
  induction n with
  | zero => exact Finset.empty_subset _
  | succ n ih =>
    exact Finset.Subset.trans (step_mono (by rfl) (by rfl) ih) (H.advances (hc n))

theorem converged {clock : Nat → Nat}
    (hc : ∀ n, H.CoveredBy (clock n) (clock (n + 1))) {t : Nat} (ht : clock (u.card ^ 2) ≤ t) :
    H.table t = closure u rs :=
  Finset.Subset.antisymm (H.upper t) (Finset.Subset.trans (H.catches_up hc _) (H.grows ht))

/-- The bound is in merge events. Each worker must see its premises,
but no worker has to read a complete snapshot. -/
theorem bounded_delay (delay : Nat) (hc : ∀ t, H.CoveredBy t (t + delay))
    {t : Nat} (ht : u.card ^ 2 * delay ≤ t) : H.table t = closure u rs :=
  H.converged (clock := fun n => n * delay) (fun n => by rw [Nat.succ_mul]; exact hc _) ht

/-- Eventual progress alone suffices, with no uniform delay bound. -/
theorem eventual (fair : ∀ s, ∃ t, H.CoveredBy s t) :
    ∃ t, ∀ i ≥ t, H.table i = closure u rs := by
  have h (n : Nat) : ∃ t, run u rs n ⊆ H.table t := by
    induction n with
    | zero => exact ⟨0, Finset.empty_subset _⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨t, ht⟩ := fair s
      exact ⟨t, Finset.Subset.trans (step_mono (by rfl) (by rfl) hs) (H.advances ht)⟩
  obtain ⟨t, ht⟩ := h (u.card ^ 2)
  exact ⟨t, fun i hi => Finset.Subset.antisymm (H.upper i)
    (Finset.Subset.trans ht (H.grows hi))⟩

theorem checkpoint_decreases (names : Nat) {w : Table} (hw : Covered w u)
    {s t : Nat} (hst : s ≤ t) :
    nodes names w (key u (H.table t)) ≤ nodes names w (key u (H.table s)) := by
  have sub (i : Nat) : Covered (H.table i) u :=
    Finset.Subset.trans (H.upper i) (run_subset _ _ _)
  exact key_mono names hw (by rfl) (sub s) (sub t) (H.grows hst)

end History
end Hstar.EGraph.Horn
