module

public import Hstar.Oracle.QLessInduction
public import Hstar.Oracle.QLessTrees
import Hstar.Oracle.QLessFusion

/-! # Positive comparison certificates and local tree reductions -/

@[expose] public noncomputable section

namespace Hstar.QLess

/-- A mutual induction rule. Indices may include a finite label and
parameters. Only already established rows and smaller calls are available. -/
theorem induction_rule {ι : Type} {r : ι → ι → Prop} (wf : WellFounded r)
    (goal : ι → Term × Term) {R : Table} (hr : R ⊆ qlessTable)
    (derive : ∀ i, Follows (R ∪ goal '' {j | r j i}) (goal i)) (i : ι) :
    goal i ∈ qlessTable := by
  induction i using wf.induction with
  | h i ih =>
    have sub : R ∪ goal '' {j | r j i} ⊆ qlessTable := by
      rintro p (hp | ⟨j, hj, rfl⟩)
      · exact hr hp
      · exact ih j hj
    have hm := step.mono sub ((mem_step_iff_follows _ _).mpr (derive i))
    rwa [show step qlessTable = qlessTable from OrderHom.map_lfp step] at hm

namespace Trees

open Observation PlotkinFlat
open Plotkin (idB)

def request (edge : Behavior) (n : Nat) : OTerm :=
  ask (quote leftCode) (quote (program edge n))

def requests (edge : Behavior) : List Nat → OTerm
  | [] => .const idB
  | n :: ns => .app (request edge n) (requests edge ns)

variable {edge : Behavior} {child : Nat → Nat → Prop}

theorem meaning_requests (R : Table) (ns : List Nat) :
    meaning R (requests edge ns) = verdict (∀ i ∈ ns, query edge i ∈ R) := by
  induction ns with
  | nil =>
    rw [requests, show meaning R (.const idB) = Completion.embed idB from OTerm.osem_const _]
    simp [verdict]
  | cons i ns ih =>
    rw [requests, show meaning R (.app _ _) = Completion.app (meaning R (request edge i))
      (meaning R (requests edge ns)) from (Completion.app_osem (directed_approx R) _ _).symm,
      request, meaning_ask_quote, ih, verdict_and]
    simp [query]

/-- Only the remaining children need be listed. Every omitted child
requires positive evidence from the previous table. -/
theorem reduce_step (he : ComputesChild edge child) (R : Table) (n : Nat) (ns : List Nat)
    (valid : ∀ i ∈ ns, child i n)
    (cover : ∀ i, child i n → i ∈ ns ∨ query edge i ∈ R) :
    meaning (step R) (request edge n) = meaning R (requests edge ns) := by
  rw [request, meaning_ask_quote, meaning_requests]
  change verdict (query edge n ∈ step R) = _
  rw [query_mem_step_iff he]
  exact congrArg verdict (propext ⟨fun h i hi => h i (valid i hi),
    fun h i hi => (cover i hi).elim (h i) id⟩)

theorem reduce (he : ComputesChild edge child) (n : Nat) (ns : List Nat)
    (valid : ∀ i ∈ ns, child i n)
    (cover : ∀ i, child i n → i ∈ ns ∨ query edge i ∈ qlessTable) :
    meaning qlessTable (request edge n) = meaning qlessTable (requests edge ns) := by
  simpa only [show step qlessTable = qlessTable from OrderHom.map_lfp step] using
    reduce_step he qlessTable n ns valid cover

/-- A certified loop is negative evidence. More generally, one internal
child per member suffices, even with other children outside the set. -/
theorem reject (he : ComputesChild edge child) (s : Set Nat)
    (next : ∀ i ∈ s, ∃ j ∈ s, child j i) (n : Nat) (hn : n ∈ s) :
    meaning qlessTable (request edge n) = ⊥ := by
  have bad : ¬ Acc child n := by
    intro h
    induction h with
    | intro i _ ih =>
      obtain ⟨j, hj, hc⟩ := next i hn
      exact ih j hc hj
  rw [request, meaning_ask_quote]
  exact (verdict_le_bot _).mpr (mt (query_mem_qlessTable_iff he n).mp bad) |>.antisymm bot_le

/-- A negative certificate can be checked by inspecting only edges
among the listed nodes. No completeness requirement on the list. -/
def trapped (e : Nat → Bool) (n : Nat) (xs : List Nat) : Bool :=
  xs.contains n && xs.all fun i => xs.any fun j => e (Nat.pair i j)

theorem trapped_iff (e : Nat → Bool) (n : Nat) (xs : List Nat) :
    trapped e n xs = true ↔ n ∈ xs ∧ ∀ i ∈ xs, ∃ j ∈ xs, e (Nat.pair i j) = true := by
  simp [trapped]

theorem trapped_sound {e : Nat → Bool}
    (he : ComputesChild edge (fun i n => e (Nat.pair n i) = true))
    {n : Nat} {xs : List Nat} (h : trapped e n xs = true) :
    meaning qlessTable (request edge n) = ⊥ := by
  obtain ⟨hn, hs⟩ := (trapped_iff _ _ _).mp h
  exact reject he {i | i ∈ xs} hs n hn

/-- Completeness on a supplied finite region closed under children.
Enumerating its sublists suffices for every failing query in the region. -/
theorem trapped_complete {e : Nat → Bool}
    (he : ComputesChild edge (fun i n => e (Nat.pair n i) = true))
    (xs : List Nat) (closed : ∀ i ∈ xs, ∀ j, e (Nat.pair i j) = true → j ∈ xs)
    {n : Nat} (hn : n ∈ xs) :
    meaning qlessTable (request edge n) = ⊥ ↔ ∃ ys, ys.Sublist xs ∧ trapped e n ys = true := by
  classical
  refine ⟨fun hm => ?_, fun ⟨_, _, h⟩ => trapped_sound he h⟩
  let bad (i : Nat) := query edge i ∉ qlessTable
  have hb : bad n := by
    rw [request, meaning_ask_quote] at hm
    exact (verdict_le_bot _).mp hm.le
  let ys := xs.filter fun i => decide (bad i)
  have hy (i) : i ∈ ys ↔ i ∈ xs ∧ bad i := by simp [ys]
  refine ⟨ys, List.filter_sublist, (trapped_iff _ _ _).mpr ⟨(hy n).mpr ⟨hn, hb⟩, ?_⟩⟩
  intro i hi
  obtain ⟨hx, hbad⟩ := (hy i).mp hi
  by_contra! h
  apply hbad
  have hq : query edge i ∈ step qlessTable := by
    apply (query_mem_step_iff he _ _).mpr
    intro j hj
    by_contra hmiss
    exact (h j ((hy j).mpr ⟨closed i hx j hj, hmiss⟩)) hj
  rwa [show step qlessTable = qlessTable from OrderHom.map_lfp step] at hq

/-- Retain nodes with at least one surviving child. -/
def prune (e : Nat → Bool) (xs : List Nat) :=
  xs.filter fun i => xs.any fun j => e (Nat.pair i j)

def survivors (e : Nat → Bool) : Nat → List Nat → List Nat
  | 0, xs => xs
  | k + 1, xs => survivors e k (prune e xs)

theorem survivors_sublist (e : Nat → Bool) (k : Nat) (xs : List Nat) :
    (survivors e k xs).Sublist xs := by
  induction k generalizing xs with
  | zero => exact List.Sublist.refl _
  | succ k ih => exact (ih _).trans List.filter_sublist

theorem survivors_fixed (e : Nat → Bool) (k : Nat) (xs : List Nat) (h : xs.length ≤ k) :
    prune e (survivors e k xs) = survivors e k xs := by
  induction k generalizing xs with
  | zero =>
    have : xs = [] := by simpa using h
    subst xs
    rfl
  | succ k ih =>
    rw [survivors]
    have sub : (prune e xs).Sublist xs := List.filter_sublist
    rcases lt_or_eq_of_le sub.length_le with hl | hl
    · exact ih _ (by omega)
    have eq := sub.eq_of_length hl
    rw [eq]
    suffices ∀ i, survivors e i xs = xs by rw [this, eq]
    intro i
    induction i with
    | zero => rfl
    | succ i hi => rw [survivors, eq, hi]

theorem survives {e : Nat → Bool} {n : Nat} {ys : List Nat} (h : trapped e n ys = true)
    (k : Nat) {xs : List Nat} (sub : ys ⊆ xs) : ys ⊆ survivors e k xs := by
  induction k generalizing xs with
  | zero => exact sub
  | succ k ih =>
    apply ih
    intro i hi
    obtain ⟨j, hj, he⟩ := ((trapped_iff _ _ _).mp h).2 i hi
    exact List.mem_filter.mpr ⟨sub hi, List.any_eq_true.mpr ⟨j, sub hj, he⟩⟩

/-- A bounded computation finds all negative certificates at once. -/
theorem survives_iff {e : Nat → Bool}
    (he : ComputesChild edge (fun i n => e (Nat.pair n i) = true))
    (xs : List Nat) (closed : ∀ i ∈ xs, ∀ j, e (Nat.pair i j) = true → j ∈ xs)
    {n : Nat} (hn : n ∈ xs) :
    n ∈ survivors e xs.length xs ↔ meaning qlessTable (request edge n) = ⊥ := by
  rw [trapped_complete he xs closed hn]
  constructor
  · intro hm
    refine ⟨_, survivors_sublist e xs.length xs, (trapped_iff _ _ _).mpr ⟨hm, ?_⟩⟩
    intro i hi
    rw [← survivors_fixed e xs.length xs le_rfl] at hi
    exact List.any_eq_true.mp (List.mem_filter.mp hi).2
  · rintro ⟨ys, sub, h⟩
    exact survives h _ sub.subset ((trapped_iff _ _ _).mp h).1

/-- Exact reduction to a Boolean test on the finite region. -/
theorem finite_verdict {e : Nat → Bool}
    (he : ComputesChild edge (fun i n => e (Nat.pair n i) = true))
    (xs : List Nat) (closed : ∀ i ∈ xs, ∀ j, e (Nat.pair i j) = true → j ∈ xs)
    {n : Nat} (hn : n ∈ xs) :
    meaning qlessTable (request edge n) =
      verdict ((survivors e xs.length xs).contains n = false) := by
  have h := survives_iff he xs closed hn
  rw [request, meaning_ask_quote, ← le_bot_iff, verdict_le_bot] at h
  rw [request, meaning_ask_quote]
  apply congrArg verdict
  apply propext
  simp [h]

end Trees

end Hstar.QLess
