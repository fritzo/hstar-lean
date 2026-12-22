module

public import Hstar.A.Stopping
public import Mathlib.Data.Finset.Lattice.Fold
import Hstar.FlatCode
import Hstar.A.Basis

/-! # Necessary and sufficient per-test evidence for a finite unfolding of A -/

@[expose] public section

namespace Hstar.AStopping

open Observation (Behavior)
open Observation.Behavior ASimpleIdentity

variable {α : Type} {g : Behavior}

/-- Tests are contravariant, like comparisons with fixed upper bounds.
They need only separate outputs reachable in finite time. -/
structure Table (g : Behavior) (α : Type) where
  tests : Finset α
  holds : α → Behavior → Prop
  order : ∀ i j, app g (stage i) ≤ app g (stage j) ↔
    ∀ a ∈ tests, holds a (stage j) → holds a (stage i)

/-- An induction invariant for the identity-seeded operator. -/
def Safe (q : Behavior → Prop) : Prop :=
  ∃ inv : Behavior → Prop, inv ⊥ ∧ (∀ x, inv x → inv (app operator x)) ∧
    ∀ x, inv x → q x

theorem safe_iff (q : Behavior → Prop) : Safe q ↔ ∀ n, q (stage n) := by
  constructor
  · rintro ⟨inv, h0, step, out⟩ n
    apply out
    induction n with
    | zero => exact h0
    | succ n ih => exact step _ ih
  · intro h
    refine ⟨fun x => ∃ n, stage n = x, ⟨0, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨n + 1, rfl⟩
    · rintro _ ⟨n, rfl⟩
      exact h n

/-- At a proposed stopping point only surviving tests need invariants. -/
theorem Table.exact_iff (t : Table g α) (n : Nat) :
    Exact g n ↔ ∀ a ∈ t.tests, t.holds a (stage n) → Safe (t.holds a) := by
  constructor
  · intro h a ha he
    rw [safe_iff]
    intro i
    exact (t.order i n).mp ((app_mono le_rfl (stage_le i)).trans h.ge) a ha he
  · intro h
    unfold Exact
    refine le_antisymm (app_mono le_rfl (stage_le n)) ?_
    rw [aConstructor_eq_fixed, PlotkinFlat.app_fixed_le_iff]
    intro i
    exact (t.order i n).mpr fun a ha he => (safe_iff _).mp (h a ha he) i

/-- Data for a compiler. Proofs disappear at runtime. -/
inductive Evidence (q : Behavior → Prop) where
  | keep (h : Safe q)
  | drop (n : Nat) (h : ¬ q (stage n))

def Evidence.depth {q : Behavior → Prop} : Evidence q → Nat
  | .keep _ => 0
  | .drop n _ => n

namespace Table

variable (t : Table g α) (e : ∀ a, Evidence (t.holds a))

def cutoff : Nat := t.tests.sup fun a => (e a).depth

theorem exact_cutoff : Exact g (t.cutoff e) := by
  apply (t.exact_iff _).mpr
  intro a ha he
  have hle : (e a).depth ≤ t.cutoff e := Finset.le_sup (f := fun b => (e b).depth) ha
  have held := (t.order _ _).mp (app_mono le_rfl (stage_mono hle)) a ha he
  cases h : e a with
  | keep hsafe => exact hsafe
  | drop n hn =>
    rw [h] at held
    exact (hn held).elim

/-- First losses give the least possible depth for this context. -/
theorem cutoff_le_iff (first : ∀ a ∈ t.tests, ∀ j < (e a).depth, t.holds a (stage j))
    (n : Nat) : t.cutoff e ≤ n ↔ Exact g n := by
  refine ⟨(t.exact_cutoff e).later, fun he => Finset.sup_le fun a ha => ?_⟩
  by_contra! hn
  have all := (safe_iff _).mp ((t.exact_iff n).mp he a ha (first a ha n hn))
  cases h : e a with
  | keep => rw [h] at hn; exact (Nat.not_lt_zero _ hn)
  | drop j hj => exact (hj (all j)).elim

include t in
/-- Existence alone supplies no algorithm for choosing keep versus drop. -/
theorem exists_exact : ∃ n, Exact g n := by
  classical
  have cert (a : α) : Nonempty (Evidence (t.holds a)) := by
    by_cases h : Safe (t.holds a)
    · exact ⟨.keep h⟩
    · obtain ⟨n, hn⟩ := not_forall.mp (mt (safe_iff _).mpr h)
      exact ⟨.drop n hn⟩
  exact ⟨_, t.exact_cutoff (fun a => Classical.choice (cert a))⟩

end Table

end Hstar.AStopping
