module

public import Hstar.Oracle.PrincipalFolds
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Finite signed presentations of polymorphic folds -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Principal
open ClosedLambda
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "W" => embed (Algebra.denote Term.w)
local notation "C" => embed (Algebra.denote Term.c)
local notation "D" => embed (Algebra.denote boundPairs)
local notation "BOT" => embed (⊥ : Behavior)

/-- A signed bound has a positive value and its exact failure test. -/
def Dual (n a : Completion) : Prop := n = annihilator a

theorem Dual.iff {n a : Completion} (h : Dual n a) (p : Completion) :
    app n p = BOT ↔ p ≤ a := by rw [show n = _ from h, annihilator_apply_eq_bot]

theorem Dual.arrow {n a m b : Completion} (h : Dual n a) (g : Dual m b) :
    Dual (comp m (app (app C I) a)) (n ⊔ app K b) := by
  unfold Dual at *
  rw [h, g, ← arr, neg_arr]

theorem Dual.maps {n a m b : Completion} (h : Dual n a) (g : Dual m b) (f : Completion) :
    app f a ≤ b ↔ comp m f ≤ n := by
  unfold Dual at *
  rw [h, g, ← negative_iff, arr_iff]

/-- The generator k only needs to act on the graph bound by D. -/
def Acts (k s : Completion) : Prop := Action (fun x => app (app k (annihilator x)) x) s

def foldBody : Behavior := lam4 (v2 ⋆ (v0 ⋆ (v3 ⋆ v2 ⋆ v1)))
def iterBody : Behavior := lam4 (v2 ⋆ (v0 ⋆ (v3 ⋆ v2 ⋆ v1) ⋆ v1))

def foldTest (k : Completion) := app D (app (embed foldBody) k)
def iterTest (k : Completion) := app D (app (embed iterBody) k)

theorem Acts.fold_dual {k s : Completion} (h : Acts k s) :
    Dual (foldTest k) (comp Y s) := by
  unfold Acts at h
  unfold Dual foldTest
  rw [← fold h]
  symm
  apply neg_all
  intro x
  rw [neg_arr]
  apply ext_app
  intro p
  rw [comp_apply, tran_apply, identity_apply]
  generalize annihilator x = u
  approximate_completion
  unfold foldBody
  beta

theorem Acts.iter_dual {k s : Completion} (h : Acts k s) :
    Dual (iterTest k) (comp V s) := by
  unfold Acts at h
  unfold Dual iterTest
  rw [← iterate h]
  symm
  apply neg_all
  intro x
  rw [neg_arr, neg_arr]
  apply ext_app
  intro p
  simp only [comp_apply, tran_apply, identity_apply]
  generalize annihilator x = u
  approximate_completion
  unfold iterBody
  beta

/-- Add a recursive argument to the left of the previous arguments. -/
def extend : Behavior :=
  lam3 (cst (Algebra.denote .j) ⋆ v1 ⋆ (cst (Algebra.denote .k) ⋆ (v2 ⋆ v1 ⋆ v0)))

def feed : Behavior := lam3 (v2 ⋆ (v1 ⋆ v0) ⋆ v0)

theorem extend_at (k u x : Completion) :
    app (app (app (embed extend) k) u) x = u ⊔ app K (app (app k u) x) := by
  rw [← j_apply]
  approximate_completion
  unfold extend
  beta

theorem feed_at (s f x : Completion) :
    app (app (app (embed feed) s) f) x = app (app s (app f x)) x := by
  approximate_completion
  unfold feed
  beta

theorem Acts.more {k s : Completion} (h : Acts k s) :
    Acts (app (embed extend) k) (app (embed feed) s) := by
  intro f x
  dsimp only
  rw [extend_at, ← arr, arr_iff, feed_at]
  exact h _ _

theorem acts_zero : Acts (app K I) K := by
  intro f x
  dsimp only
  rw [k_apply, identity_apply, k_apply]

def endo := app (embed extend) (app K I)

theorem acts_one : Acts endo I := by
  intro f x
  dsimp only
  rw [endo, extend_at, k_apply, identity_apply, ← arr, arr_iff, identity_apply]

theorem acts_two : Acts (app (embed extend) endo) W := by
  intro f x
  dsimp only
  rw [extend_at, ← arr, arr_iff, copy_apply]
  exact (acts_one _ _).trans (by rw [identity_apply])

/-- Add an argument with a fixed bound. -/
def prefixBody : Behavior :=
  lam4 (cst (Algebra.denote .j) ⋆ v3 ⋆ (cst (Algebra.denote .k) ⋆ (v2 ⋆ v1 ⋆ v0)))

def prefixArg (n k : Completion) := app (app (embed prefixBody) n) k

theorem prefix_at (n k u x : Completion) :
    app (app (prefixArg n k) u) x = n ⊔ app K (app (app k u) x) := by
  rw [← j_apply]
  unfold prefixArg
  approximate_completion
  unfold prefixBody
  beta

theorem Acts.param {k s n a : Completion} (h : Acts k s) (ha : Dual n a) :
    Acts (prefixArg n k) (comp s (app (app C I) a)) := by
  intro f x
  dsimp only
  rw [prefix_at, show n = _ from ha]
  exact action_param h a f x

theorem dual_lists {n a : Completion} (h : Dual n a) :
    Dual (iterTest (prefixArg n endo)) (comp V (app (app C I) a)) := by
  have he := (acts_one.param h).iter_dual
  have e (u : Completion) : comp I u = u :=
    ext_app fun x => by rw [comp_apply, identity_apply]
  rwa [e] at he

end Hstar.Observation.Completion.Principal
