module

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
public import Hstar.KernelQuote.BinaryMasks
import Hstar.KernelQuote.BinaryTest

/-! # A binary criterion for erasing both sides of a judgment -/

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

/-- Parameters of a comparison, represented entirely by three closed programs. -/
structure Classifier where
  f : Term
  g : Term
  h : Term

def Classifier.ask (c : Classifier) (x y : Term) : Claim :=
  .nle (c.f ▹ x ▹ y) ((c.g ▹ x).join (c.h ▹ y))

def classifier (l : List (Bits n × Bits m)) : Classifier :=
  let a := fun i => (l.get i).1
  let b := fun i => (l.get i).2
  ⟨both a b, upper a, upper b⟩

variable {s : Bundle} (i : basis ⊆ s) (j : Certified s)
include i j

theorem classified (l : List (Bits n × Bits m)) (x : Bits n) (y : Bits m) :
    Proves s ((classifier l).ask (code x) (code y)) ↔ (x,y) ∈ l := by
  rw [List.mem_iff_get]
  simp only [Prod.ext_iff]
  exact binary (fun k => (l.get k).1) (fun k => (l.get k).2) i j x y

theorem recover {α β : Type} (p : α → Bits n) (q : β → Bits m) (R : α → β → Prop) :
    (∃ c : Classifier, ∀ x y, Proves s (c.ask (code (p x)) (code (q y))) ↔ R x y) ↔
    (∀ x y u v, p x = p u → q y = q v → R x y → R u v) := by
  classical
  constructor
  · rintro ⟨c,e⟩ x y u v a b
    rw [← e,← e,a,b]
    exact id
  intro h
  let S : Set (Bits n × Bits m) := {z | ∃ x y, (p x,q y) = z ∧ R x y}
  refine ⟨classifier S.toFinite.toFinset.toList,fun x y => ?_⟩
  rw [classified i j]
  simp only [Finset.mem_toList,Set.Finite.mem_toFinset,S,Set.mem_ofPred_eq,Prod.mk.injEq]
  exact ⟨fun ⟨u,v,⟨a,b⟩,e⟩ => h u v x y a b e,fun e => ⟨x,y,⟨rfl,rfl⟩,e⟩⟩

end Table

end Hstar.KernelQuote
