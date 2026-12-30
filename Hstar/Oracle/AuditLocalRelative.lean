module

public import Hstar.Oracle.AuditLocalExact

/-! # Ground conversion with the single seed equation as a hypothesis

For an arbitrary data presentation, add one ground equation for its
decoder at its seed. Every conversion then follows from congruence,
substitution, constants and the six closed laws. The orbit check is
needed separately to justify the additional equation in the completion.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Audit.Basis
open Hstar.Algebra
open Reflection.Finite (Alphabet)
open LocalData (tags Equation)
local infixl:70 " ▹ " => Term.app

/-- Add a single ground equation to the closed calculus. -/
inductive Assuming (a : Alphabet) : Term → Term → Prop where
  | base {x y} : Derives x y → Assuming a x y
  | seed : Assuming a (a.k ▹ a.z) .k
  | symm {x y} : Assuming a x y → Assuming a y x
  | trans {x y z} : Assuming a x y → Assuming a y z → Assuming a x z
  | ap {f g x y} : Assuming a f g → Assuming a x y → Assuming a (f ▹ x) (g ▹ y)

variable {a : Alphabet} {x y : Term}

/-- Replace any previous background equations with the closed calculus
and the seed equation. -/
def relative (a : Alphabet) : Alphabet := { a with extra := Assuming a }

theorem Assuming.discharge (seed : Derives (a.k ▹ a.z) .k)
    (d : Assuming a x y) : Derives x y := by
  induction d with
  | base e => exact e
  | seed => exact seed
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | ap _ _ i j => exact i.ap j

private theorem of_open (e : (Algebra.denote x : Open) = Algebra.denote y) : Assuming a x y :=
  .base ((exact_iff ..).mpr ((closed_iff ..).mpr e))

theorem of_equation (e : Equation (relative a) x y) : Assuming a x y := by
  cases e with
  | extra b => exact b
  | seed =>
    exact (of_open (seed_constant open_base a.k a.z)).trans
      (.ap (.base (.refl _)) .seed)
  | applyConst => exact of_open (apply_constant open_base _ _)
  | branch => exact of_open (right_branch open_base _ _ _)
  | unfoldFold => exact of_open (unfold_fold open_base _ _ _ _ _)

private def bare : Alphabet where
  z := .k
  s := .inr
  k := .identity

private theorem inherited (e : Finite.Converts bare x y) : Assuming a x y :=
  of_open (equations ⟨open_base,open_top,Algebra.identity_apply _,
    fun _ => Algebra.identity_apply _,fun b => False.elim b⟩ e)

theorem relative_iff (a : Alphabet) (x y : Term) :
    Finite.Converts (tags (relative a)) x y ↔ Assuming a x y := by
  refine ⟨fun d => ?_,fun e => .extra (.extra e)⟩
  induction d with
  | extra e => exact of_equation e
  | base e => exact inherited (.base e)
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | ap _ _ i j => exact i.ap j
  | under => exact inherited (.under _ _)
  | beta => exact inherited (.beta _)
  | tagSeed => exact inherited .tagSeed
  | tagNext => exact inherited .tagNext
  | cancel => exact inherited .cancel
  | previous => exact inherited .previous
  | seed => exact inherited (.seed _ _ _)
  | next => exact inherited (.next _ _ _ _)

theorem relative_valid (h : a.OrbitValid) : (relative a).OrbitValid := by
  refine ⟨h.toOrbitSplit,?_⟩
  intro f g d
  change Assuming a f g at d
  induction d with
  | base e => exact (withAudit_valid h).sound ((exact_iff ..).mp e)
  | seed => rw [DataTerms.value_app]; exact h.seed
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | ap _ _ i j => rw [DataTerms.value_app,DataTerms.value_app,i,j]

end Hstar.Observation.Completion.Reflection.Audit.Basis
