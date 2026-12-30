module

public import Hstar.Oracle.RankFoldIndex
import Hstar.Oracle.AuditPrograms

/-! # Generating the entire program algebra from identity by one binary operation
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace PointBasis
open Hstar.Algebra
open Audit (act compose)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

/-- The action on f discards one argument on each side of its input. -/
def delay := Term.k ◆ (Term.b ▹ .k)
def first := Term.k ▹ (Term.k ▹ (Term.k ▹ .k))
def second := Term.k ▹ delay
def third := Term.pair ▹ .s ▹ .j
def pass (x : Term) := Term.c ▹ .identity ▹ x
def seed := pass third ◆ pass second ◆ pass first

variable {D : Type*} [CombinatoryAlgebra D]
local notation "v(" t ")" => (Algebra.denote t : D)
local notation "I" => v(Term.identity)
local notation "K" => v(Term.k)
local notation "G" => v(seed)

def node (x y : D) := x ⬝ y ⬝ G

theorem pass_at (t : Term) (x : D) : v(pass t) ⬝ x = x ⬝ v(t) := by
  rw [pass,act,act,Algebra.c_apply,Algebra.identity_apply]

theorem seed_at (x : D) : G ⬝ x = x ⬝ v(first) ⬝ v(second) ⬝ v(third) := by
  simp only [seed,compose,pass_at]

theorem node_apply (x y : D) : node (node v(delay) x) y = x ⬝ y := by
  simp only [node,delay,compose,act,Algebra.k_apply,Algebra.b_apply]

variable {P : D → Prop} (i : P (Algebra.denote Term.identity)) (step : ∀ {x y}, P x → P y → P (node x y))
include i step

theorem base : P G ∧ P K ∧ P (K ⬝ K) ∧ P v(delay) := by
  have g : P G := by simpa only [node,Algebra.identity_apply] using step i i
  have k : P K := by
    simpa only [node,seed_at,Algebra.identity_apply,first,act,Algebra.k_apply] using step g i
  have u : P (K ⬝ K) := by
    simpa only [node,seed_at,first,act,Algebra.k_apply] using step g k
  have j : P v(delay) := by
    simpa only [node,seed_at,second,act,Algebra.k_apply] using step g u
  exact ⟨g,k,u,j⟩

theorem total (t : Term) : P v(t) := by
  obtain ⟨g,k,u,d⟩ := base i step
  have ap {x y} (h : P x) (j : P y) : P (x ⬝ y) := node_apply x y ▸ step (step d h) j
  have pair : P v(third) := by
    simpa only [seed_at,Algebra.k_apply] using ap (ap g (ap k u)) i
  induction t with
  | k => exact k
  | app _ _ l r => exact ap l r
  | s => simpa only [third,act,Algebra.pair_apply,Algebra.k_apply] using ap pair k
  | j => simpa only [third,act,Algebra.pair_apply,Algebra.k_apply,Algebra.identity_apply]
      using ap pair (ap k i)

omit i step

open Reflection.Finite (Alphabet Program code)
open RankFold (Computes)

def fork {a : Alphabet} (x y : Program a) :=
  Finite.ap (Finite.ap x y) (code a seed)

/-- In the finite quotient, closure under forks generates every class. -/
theorem generate {a : Alphabet} (h : Computes a) {R : Program a → Prop}
    (start : R (code a Term.identity))
    (push : ∀ {x y}, R x → R y → R (fork x y)) (u : Program a) : R u := by
  let _ := h.model
  refine Quotient.inductionOn u ?_
  intro t
  change R (code a t)
  rw [← h.run]
  exact total (P := R) (by rwa [h.run])
    (fun {x y} m n => by rw [node,h.run]; exact push m n) t

end PointBasis

end Hstar.Observation.Completion.Reflection
