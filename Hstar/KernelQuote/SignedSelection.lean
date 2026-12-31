module

import Mathlib.Data.Fintype.Pi
public import Hstar.KernelQuote.Extension
public import Hstar.KernelQuote.JoinBasis
import Hstar.KernelQuote.Patterns
import Hstar.KernelQuote.Selection

/-! # Exact information needed to recover any additional signed judgment -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom

namespace Table
variable {n m : Nat}

variable {α : Type} (p : α → Bits n) (P : α → Prop)

/-- A signed comparison can read an arbitrary property constant on each fiber. -/
theorem signed_criterion {s : Bundle} (i : basis ⊆ s) (j : Certified s) :
    (∃ f g : Term, ∀ x, Proves s (.nle (f ▹ code (p x)) (g ▹ code (p x))) ↔ P x) ↔
    (∀ x y, p x = p y → P x → P y) := by
  classical
  constructor
  · rintro ⟨f,g,e⟩ x y d
    rw [← e,← e,d]
    exact id
  intro h
  let S : Set (Bits n) := {u | ∃ x, p x = u ∧ P x}
  let l := S.toFinite.toFinset.toList
  refine ⟨lower l.get,upper l.get,fun x => ?_⟩
  rw [pattern i j,← List.mem_iff_get]
  simp only [l,Finset.mem_toList,Set.Finite.mem_toFinset,S,Set.mem_ofPred_eq]
  exact ⟨fun ⟨y,e,k⟩ => h y x e k,fun k => ⟨x,rfl,k⟩⟩

/-- The negation of a chosen bit has a signed test even on the full cube. -/
theorem absent {s : Bundle} (i : basis ⊆ s) (j : Certified s) (k : Fin n) :
    ∃ f g : Term, ∀ x : Bits n,
      Proves s (.nle (f ▹ code x) (g ▹ code x)) ↔ x k = false :=
  (signed_criterion (fun x : Bits n => x) (fun x => x k = false) i j).mpr
    (by intro x y h; rw [h]; exact id)

/-- No test for convergence alone can implement that same query. -/
theorem not_positive {s : Bundle} (i : Head.rules ⊆ s) (j : Certified s) (k : Fin n) :
    ¬ ∃ f : Term, ∀ x : Bits n, Proves s (.nle (f ▹ code x) BOT) ↔ x k = false := by
  intro h
  have a := (additional (fun x : Bits n => x) i j (fun x => x k = false)).mp h
  exact Bool.noConfusion (a (fun _ => false) (fun _ => true) (fun _ _ => rfl) rfl)

end Table

end Hstar.KernelQuote
