module

public import Hstar.Oracle.DataTerms
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.TestBand

/-! # One observation and ordinary function space

A program is apart if it separates the two Boolean selectors. In the type
language with this one atom and arrow, every positive level of equation
reflection reduces to a single fixed type. The reduction is finite.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Dependent
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "SEMI" => embed Behavior.rawSemi
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => comp
open Reflection
open Cut.OpenModel (hd tl push hd_pair tl_pair push_at)
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "PAIR" => embed (Algebra.denote Term.pair)

def Apart (x : Completion) := hd ⋅ x ≠ tl ⋅ x

theorem apart_pair (x y : Completion) : Apart (pair x y) ↔ x ≠ y := by
  rw [Apart,hd_pair,tl_pair]

/-- A single native negative order comparison suffices for the atom. -/
theorem apart_iff (x : Completion) :
    Apart x ↔ ¬ push hd tl ⋅ x ≤ push tl hd ⋅ x := by
  simp only [Apart,push_at,ne_eq]
  apply not_congr
  constructor
  · intro h
    rw [h]
  intro h
  have a := app_mono (le_refl hd) h
  have b := app_mono (le_refl tl) h
  rw [hd_pair,hd_pair] at a
  rw [tl_pair,tl_pair] at b
  exact le_antisymm a b

inductive Simple where
  | apart
  | arr (a b : Simple)

namespace Simple
local infixr:50 " ⇛ " => Simple.arr

def Has : Simple → Completion → Prop
  | .apart, x => Apart x
  | .arr a b, f => ∀ x, a.Has x → b.Has (f ⋅ x)

/-- Testing against every member of a type realizes negation. -/
theorem avoid (a : Simple) (x : Completion) :
    (a ⇛ apart).Has (PAIR ⋅ x) ↔ ¬ a.Has x := by
  change (∀ y, a.Has y → Apart (pair x y)) ↔ _
  simp only [apart_pair]
  exact ⟨fun h i => h x i rfl,fun h y i e => h (e.symm ▸ i)⟩

/-- Every completed value occurs as the second field of a first field
of some separating program. -/
def read := tl ◆ hd

theorem onto (x : Completion) : ∃ u, Apart u ∧ read ⋅ u = x := by
  refine ⟨pair (pair BOT x) (pair TOP x),(apart_pair ..).mpr ?_,?_⟩
  · intro k
    have e := congrArg (app hd) k
    rw [hd_pair,hd_pair] at e
    exact bot_ne_top e
  rw [read,comp_apply,hd_pair,tl_pair]

def tower : ℕ → Simple
  | 0 => apart ⇛ apart
  | n+1 => apart ⇛ tower n ⇛ apart

local infixl:80 " ▹ " => Term.app
open DataTerms (value)

def readTerm :=
  let ci := Term.c ▹ Term.identity
  Term.comp (ci ▹ (Term.k ▹ Term.identity)) (ci ▹ Term.k)

def convert : ℕ → Term
  | 0 => Term.c ▹ Term.b ▹ readTerm
  | n+1 => Term.comp (Term.b ▹ Term.comp Term.pair (convert n)) (convert 0)

theorem read_value : value readTerm = read := by
  simp only [readTerm,DataTerms.value_comp,DataTerms.value_app]
  rfl

theorem start (e x : Completion) : value (convert 0) ⋅ e ⋅ x = e ⋅ (read ⋅ x) := by
  simp only [convert,DataTerms.value_app,read_value]
  change C ⋅ B ⋅ read ⋅ e ⋅ x = _
  rw [tran_apply]
  exact comp_apply ..

theorem step (n : ℕ) (e x : Completion) :
    value (convert (n+1)) ⋅ e ⋅ x = PAIR ⋅ (value (convert n) ⋅ (e ⋅ (read ⋅ x))) := by
  rw [convert,DataTerms.value_comp,DataTerms.value_app,comp_apply]
  change (value (Term.comp .pair (convert n)) ◆ (value (convert 0) ⋅ e)) ⋅ x = _
  rw [comp_apply,start,DataTerms.value_comp,comp_apply]
  rfl

theorem for_all (P : Completion → Prop) : (∀ x, Apart x → P (read ⋅ x)) ↔ ∀ y, P y := by
  refine ⟨fun h y => ?_,fun h x _ => h _⟩
  obtain ⟨u,i,rfl⟩ := onto y
  exact h _ i

theorem convert_iff (n : ℕ) (e : Completion) :
    (tower n).Has (value (convert n) ⋅ e) ↔ Holds (n+1) e := by
  induction n generalizing e with
  | zero =>
    rw [tower,Has,holds_step]
    simp only [Has,start]
    exact for_all (fun x => Apart (e ⋅ x))
  | succ n ih =>
    rw [tower,Has,holds_step]
    simp only [step,avoid,ih,show apart.Has = Apart from rfl]
    exact for_all (fun x => ¬ Holds (n+1) (e ⋅ x))

end Simple
end Dependent
end Hstar.Observation.Completion
