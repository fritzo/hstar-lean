module

public import Hstar.A.Prune
public import Hstar.Oracle.ForwardLearning

/-! # Finite forward chaining for comparison under a shared pair

Each ground clause certifies its own implication. Iteration computes exactly
finite derivability for the supplied list, even with open premises.
Only a table with justified seeds can be used directly by the pruning pass.
-/

@[expose] public section

namespace Hstar.ScopedOrder.Saturation

open AStopping (Body)
open Prune (callback Solver callback_app callback_join callback_section callback_retract)

abbrev Fact := Body × Body

def Valid (q : Fact) : Prop := Below (callback q.1) (callback q.2)

structure Clause where
  premises : Finset Fact
  conclusion : Fact
  sound : (∀ q ∈ premises, Valid q) → Valid conclusion

/-- A rule instance has exactly the indicated set of premises. -/
def rules (cs : List Clause) : Forward.Rules Fact :=
  fun ps q => ∃ c ∈ cs, c.premises = ps ∧ c.conclusion = q

def heads (cs : List Clause) : Finset Fact := (cs.map Clause.conclusion).toFinset

def step (cs : List Clause) (s : Finset Fact) : Finset Fact :=
  s ∪ heads (cs.filter fun c => decide (c.premises ⊆ s))

theorem mem_step (cs : List Clause) (s : Finset Fact) (q : Fact) :
    q ∈ step cs s ↔ q ∈ s ∨ ∃ c ∈ cs, c.premises ⊆ s ∧ c.conclusion = q := by
  simp only [step, heads, Finset.mem_union, List.mem_toFinset, List.mem_map,
    List.mem_filter, decide_eq_true_eq, and_assoc]

theorem keep (cs : List Clause) (s : Finset Fact) : s ⊆ step cs s :=
  fun q h => (mem_step cs s q).mpr (.inl h)

/-- Stop at the first fixed point or when the round budget runs out. -/
def run (cs : List Clause) : Nat → Finset Fact → Finset Fact
  | 0, s => s
  | n + 1, s =>
    let t := step cs s
    if t = s then s else run cs n t

def saturate (cs : List Clause) (s : Finset Fact) : Finset Fact :=
  run cs (heads cs \ s).card s

private theorem decreases (cs : List Clause) (s : Finset Fact) (hne : step cs s ≠ s) :
    (heads cs \ step cs s).card < (heads cs \ s).card := by
  apply Finset.card_lt_card
  refine ⟨fun q h => ?_, fun sub => ?_⟩
  · obtain ⟨hc, hn⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨hc, fun hs => hn (keep cs s hs)⟩
  · apply hne
    refine Finset.Subset.antisymm ?_ (keep cs s)
    intro q hq
    rcases (mem_step cs s q).mp hq with h | ⟨c, hc, _, he⟩
    · exact h
    · have hh : q ∈ heads cs := List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, he⟩)
      exact Classical.byContradiction fun hn =>
        (Finset.mem_sdiff.mp (sub (Finset.mem_sdiff.mpr ⟨hh, hn⟩))).2 hq

private theorem stable (cs : List Clause) (n : Nat) (s : Finset Fact)
    (h : (heads cs \ s).card ≤ n) : step cs (run cs n s) = run cs n s := by
  induction n generalizing s with
  | zero =>
    rw [run]
    exact Classical.byContradiction fun hn => Nat.not_lt_zero _ ((decreases cs s hn).trans_le h)
  | succ n ih =>
    rw [run]
    split
    · assumption
    · rename_i hn
      exact ih _ (Nat.le_of_lt_succ ((decreases cs s hn).trans_le h))

private theorem run_keep (cs : List Clause) (n : Nat) (s : Finset Fact) :
    s ⊆ run cs n s := by
  induction n generalizing s with
  | zero => exact Finset.Subset.refl _
  | succ n ih =>
    rw [run]
    split
    · exact Finset.Subset.refl _
    · exact Finset.Subset.trans (keep cs s) (ih _)

private theorem run_derives (cs : List Clause) (n : Nat) (s : Finset Fact)
    (base : Set Fact) (h : ∀ q ∈ s, Forward.Derives (rules cs) base q) :
    ∀ q ∈ run cs n s, Forward.Derives (rules cs) base q := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [run]
    split
    · exact h
    · apply ih
      intro q hq
      rcases (mem_step cs s q).mp hq with hs | ⟨c, hc, sub, rfl⟩
      · exact h _ hs
      · exact .infer (F := c.premises) ⟨c, hc, rfl, rfl⟩ fun _ hr => h _ (sub hr)

theorem mem_saturate_iff (cs : List Clause) (s : Finset Fact) (q : Fact) :
    q ∈ saturate cs s ↔ Forward.Derives (rules cs) (s : Set Fact) q := by
  constructor
  · exact run_derives cs _ s _ (fun _ hs => .given hs) q
  · intro d
    apply d.sound (model := (saturate cs s : Set Fact))
    · exact fun _ hs => run_keep cs _ s hs
    · rintro ps _ ⟨c, hc, rfl, rfl⟩ hp
      change c.conclusion ∈ run cs _ s
      rw [← stable cs _ s le_rfl]
      exact (mem_step _ _ _).mpr (.inr ⟨c, hc, hp, rfl⟩)

theorem sound (cs : List Clause) (s : Finset Fact) (hs : ∀ q ∈ s, Valid q) :
    ∀ q ∈ saturate cs s, Valid q := by
  intro q h
  apply ((mem_saturate_iff cs s q).mp h).sound (model := {p | Valid p})
  · exact fun _ ha => hs _ ha
  · rintro _ _ ⟨c, _, rfl, rfl⟩ hp
    exact c.sound hp

def lookup (s : Finset Fact) (hs : ∀ q ∈ s, Valid q) : Solver :=
  fun x y => if h : (x, y) ∈ s then some ⟨hs (x, y) h⟩ else none

def solver (cs : List Clause) (s : Finset Fact) (hs : ∀ q ∈ s, Valid q) : Solver :=
  lookup (saturate cs s) (sound cs s hs)

theorem solver_iff (cs : List Clause) (s : Finset Fact) (hs : ∀ q ∈ s, Valid q)
    (x y : Body) :
    (solver cs s hs x y).isSome = true ↔ Forward.Derives (rules cs) (s : Set Fact) (x, y) := by
  rw [← mem_saturate_iff, solver, lookup]
  split <;> simp_all only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true,
    iff_self]

/-- The empty seed table gives an unconditional solver. -/
def proved (cs : List Clause) : Solver := solver cs ∅ (by simp)

/-- Discharging a finite list of assumptions against an independently
saturated table also discharges every consequence, including when the
two lists of clauses differ. -/
theorem discharge {cs ds : List Clause} {s t : Finset Fact}
    (incl : ∀ c ∈ cs, c ∈ ds) (provedSeed : s ⊆ saturate ds t) :
    saturate cs s ⊆ saturate ds t := by
  intro q hq
  apply ((mem_saturate_iff cs s q).mp hq).sound (model := (saturate ds t : Set Fact))
  · exact fun _ hs => provedSeed hs
  · rintro _ _ ⟨c, hc, rfl, rfl⟩ hp
    change c.conclusion ∈ saturate ds t
    exact (mem_saturate_iff ds t _).mpr (.infer (F := c.premises)
      ⟨c, incl c hc, rfl, rfl⟩ fun p h => (mem_saturate_iff ds t p).mp (hp p h))

namespace Clause

def refl (x : Body) : Clause :=
  ⟨∅, (x, x), fun _ => Below.refl _⟩

def trans (x y z : Body) : Clause where
  premises := {(x, y), (y, z)}
  conclusion := (x, z)
  sound h := Below.trans (y := callback y) (h (x, y) (by simp)) (h (y, z) (by simp))

def app (f g x y : Body) : Clause where
  premises := {(f, g), (x, y)}
  conclusion := (.app f x, .app g y)
  sound h := by
    simp only [Valid, callback_app]
    exact Below.point_mono (h (f, g) (by simp)) (h (x, y) (by simp))

def joinLeft (x y : Body) : Clause where
  premises := ∅
  conclusion := (x, .app (.app (.const .j) x) y)
  sound _ := by
    simp only [Valid, callback_join]
    exact of_le le_sup_left

def joinRight (x y : Body) : Clause where
  premises := ∅
  conclusion := (y, .app (.app (.const .j) x) y)
  sound _ := by
    simp only [Valid, callback_join]
    exact of_le le_sup_right

def join (x y z : Body) : Clause where
  premises := {(x, z), (y, z)}
  conclusion := (.app (.app (.const .j) x) y, z)
  sound h := by
    simp only [Valid, callback_join]
    exact join_below (h (x, z) (by simp)) (h (y, z) (by simp))

def toSection (x y : Body) : Clause where
  premises := {(.app (.var 1) x, y)}
  conclusion := (x, .app (.var 0) y)
  sound h := by
    simp only [Finset.mem_singleton, forall_eq, Valid, callback_retract, callback_section] at h ⊢
    exact (adjunction _ _).mp h

def toRetraction (x y : Body) : Clause where
  premises := {(x, .app (.var 0) y)}
  conclusion := (.app (.var 1) x, y)
  sound h := by
    simp only [Finset.mem_singleton, forall_eq, Valid, callback_retract, callback_section] at h ⊢
    exact (adjunction _ _).mpr h

end Clause
end Hstar.ScopedOrder.Saturation
