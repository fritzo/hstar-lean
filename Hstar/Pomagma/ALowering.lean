module

import Hstar.Pomagma.CompletedOrder
public import Hstar.A.ObservationCut
public import Hstar.Pomagma.IntersectionPower
public import Hstar.Pomagma.ObservationBounds

/-! # Lower A using a finite table with a progress certificate -/

@[expose] public section

namespace Hstar.Pomagma.Completed.Lowering

open Observation AStopping

/-- A finite auxiliary state can also carry information that the final
observation forgets. Only transitions along the bottom orbit matter. -/
theorem Certified.stop {c : Completion} {k n : Nat} (hc : Certified c k n)
    (g : Behavior) (clock : Clock) (y : Nat → Completion) (hy : Monotone y)
    (range : ∀ i, y i ∈ Set.range (Completion.app c))
    (step : ∀ i, y i = y (i + 1) → y (i + 1) = y (i + 2))
    (readout : ∀ i, y i = y (i + 1) →
      Behavior.app g (clock.atTick i) = Behavior.app g (clock.atTick (i + 1))) :
    Exact g (clock.depth n) := by
  classical
  obtain ⟨α, t, p, ht, hp⟩ := hc.order
  let table (i : Nat) := t.filter (p (y i))
  have sub : Antitone table := by
    intro i j hij a ha
    obtain ⟨hat, he⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hat, (hp _ (range i) _ (range j)).mp (hy hij) a hat he⟩
  have eq (i : Nat) (he : (table i).card = (table (i + 1)).card) : y i = y (i + 1) := by
    have ht' := Finset.eq_of_subset_of_card_le (sub (Nat.le_succ i)) he.le
    refine (hy (Nat.le_succ i)).antisymm ((hp _ (range _) _ (range _)).mpr ?_)
    intro a ha hx
    have hm : a ∈ table i := Finset.mem_filter.mpr ⟨ha, hx⟩
    rw [← ht'] at hm
    exact (Finset.mem_filter.mp hm).2
  refine AStopping.stop g clock n (fun i => (table i).card)
    ((Finset.card_le_card (Finset.filter_subset _ _)).trans ht)
    (fun _ _ h => Finset.card_le_card (sub h)) ?_ (fun i he => readout i (eq i he))
  intro i he
  exact congrArg (fun z => (t.filter (p z)).card) (step i (eq i he))

/-- The output itself suffices when equality persists on the chosen clock. -/
theorem Certified.stop_cast {c : Completion} {k n : Nat} (hc : Certified c k n)
    (g : Behavior) (clock : Clock)
    (range : ∀ i, Completion.embed (Behavior.app g (clock.atTick i)) ∈ Set.range (Completion.app c))
    (step : ∀ i, Behavior.app g (clock.atTick i) = Behavior.app g (clock.atTick (i + 1)) →
      Behavior.app g (clock.atTick (i + 1)) = Behavior.app g (clock.atTick (i + 2))) :
    Exact g (clock.depth n) :=
  hc.stop g clock _ (fun _ _ h => (Completion.embed_le_iff _ _).mpr
    (Behavior.app_mono le_rfl (clock.mono h))) range
    (fun i he => congrArg Completion.embed (step i ((embed_eq _ _).mp he)))
    (fun _ he => (embed_eq _ _).mp he)

/-- The old certificate already gives a separating table for any
context whose finite approximations are fixed by the cast. -/
theorem Certified.exists_table {c : Completion} {k n : Nat} (hc : Certified c k n)
    (g : Behavior)
    (hr : ∀ i, Completion.embed (Behavior.app g (stage i)) ∈ Set.range (Completion.app c)) :
    ∃ (α : Type) (t : Table g α), t.tests.card ≤ n := by
  obtain ⟨α, t, p, ht, hp⟩ := hc.order
  refine ⟨α, ⟨t, fun a x => p (Completion.embed (Behavior.app g x)) a, ?_⟩, ht⟩
  intro i j
  exact (Completion.embed_le_iff _ _).symm.trans (hp _ (hr i) _ (hr j))

theorem Certified.exists_depth {c : Completion} {k n : Nat} (hc : Certified c k n)
    (g : Behavior)
    (hr : ∀ i, Completion.embed (Behavior.app g (stage i)) ∈ Set.range (Completion.app c)) :
    ∃ d, Exact g d := by
  obtain ⟨_, t, _⟩ := hc.exists_table g hr
  exact t.exists_exact

open Observation.Behavior ASimpleIdentity

/-- Specialize the recursive definition of A to a binary numeral. -/
def finiteA (n : Nat) : Term := .app (.app (numeral n) operatorTerm) .bottom

theorem finiteA_denote (n : Nat) : (Algebra.denote (finiteA n) : Behavior) = stage n := by
  apply (embed_eq _ _).mp
  change sem (finiteA n) = _
  rw [finiteA, sem_app, sem_app, numeral_apply]
  induction n with
  | zero => exact congrArg Completion.embed denote_bottom
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, sem, Completion.app_embed]
    rfl

/-- The context may use its argument nonlinearly. -/
def lowerA (context : Term) (n : Nat) (_ : Exact (Algebra.denote context) n) : Term :=
  .app context (finiteA n)

theorem lowerA_correct (context : Term) (n : Nat) (proof : Exact (Algebra.denote context) n) :
    sem (lowerA context n proof) = sem (.app context .aConstructor) := by
  apply congrArg Completion.embed
  change app (Algebra.denote context) (Algebra.denote (finiteA n)) = _
  rw [finiteA_denote]
  exact proof

/-- Compute a depth from individual test certificates, without a clock. -/
def lowerTable {α : Type} (context : Term) (t : Table (Algebra.denote context) α)
    (e : ∀ a, Evidence (t.holds a)) : Term :=
  lowerA context (t.cutoff e) (t.exact_cutoff e)

theorem lowerTable_correct {α : Type} (context : Term) (t : Table (Algebra.denote context) α)
    (e : ∀ a, Evidence (t.holds a)) :
    sem (lowerTable context t e) = sem (.app context .aConstructor) :=
  lowerA_correct _ _ _

end Hstar.Pomagma.Completed.Lowering
