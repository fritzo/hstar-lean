module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.SamplingPositive

/-! # Sums and products of callback restrictions
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Generation.Layer
open Samples DataTerms
local notation "I" => embed (Algebra.denote Term.identity)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "B" => embed (Algebra.denote Term.b)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "S" => embed (Algebra.denote Term.s)
local notation "PR" => embed (Algebra.denote Term.pair)
local notation "L" => Trees.leaf
local notation "R" => embed (Algebra.denote Term.inr)

def choice (a b : Completion) :=
  app (app S (comp PR (comp a (Orbit.shift L)))) (comp b (Orbit.shift R))

def tensor (a b : Completion) := comp box (DataPrograms.pairEnum a b)

theorem choice_at (a b p : Completion) :
    app (choice a b) p = pair (app a (comp p L)) (app b (comp p R)) := by
  simp only [choice,subs_apply,comp_apply,Orbit.shift,tran_apply]
  rfl

theorem tensor_at (a b p : Completion) :
    app (tensor a b) p = app box (app a (comp b (app Horn.curryConsumer p))) := by
  rw [tensor,comp_apply,DataPrograms.pairEnum_at]

theorem pair_read (p x y : Completion) : app (pair x y) p = app (app p x) y := by
  unfold pair
  approximate_completion
  exact Algebra.pair_apply _ _ _

variable {D E : Set Completion} {a b c d : Completion}

abbrev plus (D E : Set Completion) := app L '' D ∪ app R '' E
abbrev times (D E : Set Completion) :=
  {t | ∃ x ∈ D, ∃ y ∈ E, t = pair x y}

theorem choice_support (l : Supported D a) (r : Supported E b) :
    Supported (plus D E) (choice a b) := by
  intro f g h
  rw [choice_at,choice_at]
  exact app_mono (app_mono le_rfl (l _ _ fun x d => by
    rw [comp_apply,comp_apply]
    exact h _ (Or.inl ⟨_,d,rfl⟩))) (r _ _ fun y e => by
      rw [comp_apply,comp_apply]
      exact h _ (Or.inr ⟨_,e,rfl⟩))

theorem tensor_support (l : Supported D a) (r : Supported E b) :
    Supported (times D E) (tensor a b) := by
  intro f g h
  rw [tensor_at,tensor_at]
  apply app_mono le_rfl
  apply l
  intro x d
  rw [comp_apply,comp_apply]
  apply r
  intro y e
  rw [Horn.curry_at,Horn.curry_at]
  exact h _ ⟨_,d,_,e,rfl⟩

theorem choice_keep (l : ∀ x ∈ D, Domain a x) (r : ∀ y ∈ E, Domain b y) :
    ∀ z ∈ plus D E, Domain (choice a b) z := by
  intro z hz
  apply domain_iff.mpr
  intro f
  rw [choice_at,pair_read]
  have e (p q : Completion) : app (app z p) q = app (Trees.casesOf p q) z := by
    rw [Trees.casesOf,comp_apply,box_at,box_at]
  rw [e]
  rcases hz with ⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
  · rw [Trees.cases_leaf,domain_iff.mp (l _ hx),comp_apply]
  rw [DataPrograms.cases_right,domain_iff.mp (r _ hy),comp_apply]

theorem tensor_keep (l : ∀ x ∈ D, Domain a x) (r : ∀ y ∈ E, Domain b y) :
    ∀ z ∈ times D E, Domain (tensor a b) z := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  apply domain_iff.mpr
  intro f
  rw [tensor_at,box_at,pair_read,domain_iff.mp (l _ hx),comp_apply,domain_iff.mp (r _ hy),
    Horn.curry_at]

theorem choice_uses (l : Uses a c) (r : Uses b d) : Uses (choice a b) (choice c d) :=
  (choice_support l r).increase (choice_keep (fun _ h => h) fun _ h => h)

theorem tensor_uses (l : Uses a c) (r : Uses b d) : Uses (tensor a b) (tensor c d) :=
  (tensor_support l r).increase (tensor_keep (fun _ h => h) fun _ h => h)

end Generation.Layer

end Hstar.Observation.Completion
