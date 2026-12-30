module

public import Hstar.Oracle.MemberQuantifiers
public import Hstar.Oracle.InsertionSets
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.UniqueFix

/-! # A finite positive test for equality of hereditarily finite sets
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Insertion
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

open Matching DataPrograms ClosedLambda
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "ap" => Behavior.app
variable {α : Type} {A : DataPrograms α}

/-- At r, x, y check each child of x against some child of y using r. -/
def subset := comp C (comp (app B every) (comp C (app B scan)))

theorem subset_at (r x y : Completion) :
    app (app (app subset r) x) y = app (app every (app (app C (comp scan r)) y)) x := by
  rw [subset,comp_apply,comp_apply,comp_apply,tran_apply]
  exact congrArg (fun f => app f x) (comp_apply every (app C (comp scan r)) y)

/-- Use the transpose in the reverse test so recursive calls always
decrease in the first argument. -/
def compareExpr : Expr (Fin 4) :=
  v3 ⋆ v2 ⋆ v1 ⋆ v0 ⋆ (v3 ⋆ (.const .c ⋆ v2) ⋆ v0 ⋆ v1)

def compareTerm := Expr.closeFin compareExpr.bindFin.bindFin.bindFin.bindFin

def compareStep := app (DataTerms.value compareTerm) subset

theorem compare_at (r x y : Completion) : app (app (app compareStep r) x) y =
    app (app (app (app subset r) x) y) (app (app (app subset (app C r)) y) x) := by
  unfold compareStep DataTerms.value
  approximate_completion
  change ap (ap (ap (ap (lam4 compareExpr) _) _) _) _ = _
  unfold compareExpr
  beta

def equal := app Y compareStep

theorem subset_signal {r : Completion} (x y : A.Nodes)
    (h : ∀ i, Child x i → ∀ j, Child y j →
      Signals (app (app r i.val) j.val) (obj i = obj j)) :
    Signals (app (app (app subset r) x.val) y.val) (members (obj x) ⊆ members (obj y)) := by
  rw [subset_at]
  have k : Signals (app (app every (app (app C (comp scan r)) y.val)) x.val)
      (∀ i, Child x i → ∃ j, Child y j ∧ obj i = obj j) := by
    apply every_signal x
    intro i hi
    rw [tran_apply,comp_apply]
    exact some_signal y (h i hi)
  apply k.congr
  constructor
  · intro e w hw
    obtain ⟨i,hi,rfl⟩ := (member_at w x).mp hw
    obtain ⟨j,hj,eq⟩ := e i hi
    exact (member_at _ y).mpr ⟨j,hj,eq.symm⟩
  intro sub i hi
  have l : obj i ∈ members (obj x) := (member_at _ x).mpr ⟨i,hi,rfl⟩
  obtain ⟨j,hj,eq⟩ := (member_at _ y).mp (sub l)
  exact ⟨j,hj,eq.symm⟩

theorem equal_signal (x y : A.Nodes) :
    Signals (app (app equal x.val) y.val) (obj x = obj y) := by
  revert y
  apply induction_members (P := fun i => ∀ j : A.Nodes,
    Signals (app (app equal i.val) j.val) (obj i = obj j))
  intro i ih j
  have e : equal = app compareStep equal := UniqueFix.unfold _
  rw [e,compare_at]
  have k := subset_signal (r := equal) i j fun u hu v _ => ih u hu v
  have l := subset_signal (r := app C equal) j i (by
    intro v _ u hu
    rw [tran_apply]
    exact (ih u hu v).congr eq_comm)
  exact (k.and l).congr (Set.Subset.antisymm_iff.symm.trans (members_injective A).eq_iff)

end Hstar.Observation.Completion.Insertion
