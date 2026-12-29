module

public import Hstar.Oracle.FoldModel
import Hstar.CombinatorEquations
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # A finite fold and a concrete interpretation of full second-order arithmetic

One untyped program satisfies both recursion equations on arbitrary completed
arguments. Specialize the generic calculus to the two Scott constructors.
The only uses of the natural numbers in the model proof are to identify
the carrier and check the enumeration.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Shallow.ScottFold
open Basis Generation ClosedLambda
open PartrecCompiler (num)

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "R" => embed (Algebra.denote Term.inr)
local notation "G" => embed natGuard
local notation "ap" => Behavior.app

/-- Given recursion variable q, functions f and h, parameter x and input y,
return y (f x) (fun t => h (q f h x t) x). -/
def body : Expr (Fin 5) :=
  v0 ⋆ (v3 ⋆ v1) ⋆ (.const .b ⋆ (.const .c ⋆ v2 ⋆ v1) ⋆ (v4 ⋆ v3 ⋆ v2 ⋆ v1))

/-- Explicit syntax uses substitution, constants and the existing least fixed point. -/
def term : Term :=
  .app .leastFixedPoint (Expr.closeFin body.bindFin.bindFin.bindFin.bindFin.bindFin)

def program := embed (Algebra.denote term)

private theorem unfold_program :
    (Algebra.denote term : Behavior) = ap (lam5 body) (Algebra.denote term) := by
  change ap (Algebra.denote .leastFixedPoint) (lam5 body) =
    ap (lam5 body) (ap (Algebra.denote .leastFixedPoint) (lam5 body))
  rw [Behavior.leastFixedPoint_apply, ← Behavior.fixed_unfold]

private theorem seed (f h x : Behavior) :
    ap (ap (ap (ap (Algebra.denote term) f) h) x) (Algebra.denote .k) = ap f x := by
  rw [unfold_program, lam5_apply]
  unfold body
  simp only [Algebra.eval]
  exact Behavior.k_apply _ _

private theorem next (f h x y : Behavior) :
    ap (ap (ap (ap (Algebra.denote term) f) h) x) (Behavior.inr y) =
    ap (ap h (ap (ap (ap (ap (Algebra.denote term) f) h) x) y)) x := by
  conv_lhs => rw [unfold_program, lam5_apply]
  unfold body
  simp only [Algebra.eval]
  change ap (ap (Behavior.inr y) (ap f x))
    (ap (ap (Algebra.denote .b) (ap (ap (Algebra.denote .c) h) x))
      (ap (ap (ap (Algebra.denote term) f) h) x)) = _
  rw [Behavior.inr_apply, Behavior.b_eval, Behavior.tran_apply]

theorem isFold : IsFold K R program := by
  constructor
  · intro f h x
    change app (app (app (app (embed (Algebra.denote term)) f) h) x) K = _
    approximate_completion
    exact seed _ _ _
  intro f h x y
  change app (app (app (app (embed (Algebra.denote term)) f) h) x) (app R y) =
    app (app h (app (app (app (app (embed (Algebra.denote term)) f) h) x) y)) x
  approximate_completion
  exact next _ _ _ _

/-- Observe the second branch with a specified handler. -/
def observe (t : Completion) := comp (app box t) (app box BOT)

theorem observe_left (t : Completion) : app (observe t) K = BOT := by
  rw [observe, comp_apply, box_at, box_at, k_apply]

theorem observe_right (t x : Completion) : app (observe t) (app R x) = app t x := by
  rw [observe, comp_apply, box_at, box_at]
  approximate_completion
  exact Behavior.inr_apply _ _ _

def carrier := concrete.isNum concrete.i

theorem decoded (x : Completion) : Decodes (app carrier x) (Cut.number x) := by
  have h := decodes_isNum I x
  rwa [identity_apply] at h

theorem guarded : Guards Cut.number G := by
  intro p q
  rw [natGuard_le]
  constructor
  · intro h x hx
    obtain ⟨n, rfl⟩ := (Cut.number_iff _).mp hx
    exact h n
  exact fun h n => h _ ((Cut.number_iff _).mpr ⟨n, rfl⟩)

theorem isolated : Isolated Cut.number := by
  have e : Cut.number = fun x => ∃ n, x = embed (DiscreteTestable.nat.encode n) := by
    funext x
    rw [Cut.number_iff]
    apply propext
    apply exists_congr
    intro n
    change _ ↔ x = embed (TestingLogic.Testable.numeral n)
    rw [Reach.numeral_eq]
  rw [e]
  exact DiscreteTestable.nat.isolated

theorem left_mem : Cut.number K := (Cut.number_iff _).mpr ⟨0, rfl⟩

theorem right_mem (x : Completion) (hx : Cut.number x) : Cut.number (app R x) := by
  obtain ⟨n, rfl⟩ := (Cut.number_iff _).mp hx
  exact (Cut.number_iff _).mpr ⟨n + 1, app_embed _ _⟩

theorem covered : Covers G (orbit K R) := by
  have e (n : ℕ) : run K R n = embed (num n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [run, ih, app_embed]; rfl
  apply (covers_iff_subset guarded isolated (orbit_enumerates K R)
    (by rintro _ ⟨n, rfl⟩; exact run_mem left_mem right_mem n)).mpr
  intro x hx
  obtain ⟨n, rfl⟩ := (Cut.number_iff _).mp hx
  exact ⟨n, e n⟩

theorem rules : concrete.FoldRules Valid carrier G K R (orbit K R) program :=
  FoldRules.sound decoded guarded isolated left_mem right_mem isFold

theorem data : concrete.FreeData Valid carrier G K R (orbit K R) (observe I) (observe TOP) where
  isolated := (unequal_iff_isolated decoded).mpr isolated
  seed := (valid_at_value decoded K).mpr left_mem
  next := (valid_unaryOn decoded R).mpr right_mem
  covered := covered
  inverse := by
    change comp (observe I) R = I
    apply ext_app
    intro x
    rw [comp_apply, observe_right]
  left_tag := observe_left _
  right_tag := by
    change comp (observe TOP) R = app K TOP
    apply ext_app
    intro x
    rw [comp_apply, observe_right, top_apply, k_apply]

/-- The concrete fold interpretation discharges every required rule. -/
theorem closed : (concrete.byFolds program).Closed Valid :=
  FoldRules.closed (b := concrete) rules data

theorem export_eq {x y : Power.Term [.num] .num}
    (proof : Power.Deriv .full (.all .num (.eq x y))) :
    app G (Shallow.prog (concrete.byFolds program) x) =
      app G (Shallow.prog (concrete.byFolds program) y) := by
  obtain ⟨h, k⟩ := Power.shallow_export_eq closed proof
  exact le_antisymm h k

end Hstar.Observation.Completion.Shallow.ScottFold
