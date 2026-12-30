module

public import Hstar.Oracle.LayerArithmetic
public import Hstar.Oracle.LocalSpelling
import Hstar.Oracle.CompletedOrder

/-! # A unary Horn theory of arithmetic on any infinite certified finite shape
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation.Layer
local notation "I" => embed (Algebra.denote Term.identity)
local notation "R" => embed (Algebra.denote Term.inr)

open DataTerms Reflection.LocalData
open Power (Ctx Pred Env)
local infixr:60 " ◆ " => Term.comp

namespace Shape
variable {a : Shape} {f dec : Term}

/-- A uniform choice of a finite target, a lower bound and soundness
on all closed targets. The source is the full reference calculus. -/
theorem Checks.strength (h : a.Checks f dec) (d : (a.data f).Infinite) :
    let t := a.alphabet f dec
    (∀ {Γ : Ctx} (p : Pred Γ), Power.Deriv .full p → Theorem t (target t p)) ∧
      (∀ (p : Pred []) (ρ : Env []), Theorem t (target t p) → Power.eval ρ p) :=
  ⟨fun _ u => Reflection.LocalData.compile _ u,fun p ρ => Reflection.LocalData.correct (h.of_infinite d) p ρ⟩

theorem Checks.whole (h : a.Checks f dec) :
    Selectable (a.data f) ∧ Guards (a.data f) (guard (value (enumTerm a.transformer f))) := by
  rw [value_enum]
  exact certified a.presents a.regular
    ((roundTrip_iff (generated a.regular.mono _)
      a.regular (presents_arguments a.presents a.regular.mono _)).mpr ((check_iff ..).mp h))

theorem canonical (a : Shape) : a.Checks .identity .identity := by
  apply (check_iff ..).mpr
  intro x _
  rw [show value .identity = I from rfl,identity_apply,identity_apply]

def trees (z : Term) := either (atom z) (both slot slot)

theorem trees_infinite (z : Term) : ((trees z).data .identity).Infinite :=
  ((trees z).canonical.infinite_iff).mpr ⟨rfl,rfl⟩

theorem trees_valid (z : Term) : ((trees z).alphabet .identity .identity).OrbitValid :=
  (trees z).canonical.of_infinite (trees_infinite z)

/-- The chosen arithmetic step duplicates the argument in both fields. -/
theorem tree_step (z : Term) (x : Completion) :
    app (value ((trees z).alphabet .identity .identity).s) x = app R (pair x x) := by
  change app (value (Term.identity ◆ (Term.inr ◆
    Reflection.Formal.push Term.identity Term.identity))) _ = _
  rw [value_comp,comp_apply,show value .identity = I from rfl,identity_apply,value_comp,
    comp_apply,Reflection.Merge.pair_at,show value .identity = I from rfl,identity_apply]
  rfl

end Shape

end Hstar.Observation.Completion.Generation.Layer
