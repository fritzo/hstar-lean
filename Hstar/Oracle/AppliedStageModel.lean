module

public import Hstar.Oracle.AppliedStages
public import Hstar.Oracle.AppliedModel
import Hstar.Oracle.StageModel
import Hstar.Oracle.StageObservation
import Hstar.Oracle.CompletedOrder

/-! # Extend the finite path construction by the constant bottom recursion -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Hstar.Membership Hstar.Membership.Relations
open Indexed (Rule Models box build single)
namespace Applying
open Formal (first second)
variable {A : Type} {n : Nat}
local notation "BOT" => Term.bottom

open Indexed (unchanged valueAt changed)
open Completion.Stages (stage limit unfold small_failure)
open DataTerms (value value_bot)
namespace Recursion
local notation "bot" => embed (⊥ : Behavior)
local notation "K" => embed (Algebra.denote Term.k)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)

theorem realize {z : Completion} (m : Witness concrete z) (d : Addresses z) :
    ∃ t, Stages concrete z t := by
  classical
  let e := edge concrete z
  obtain ⟨a,k⟩ := m.universeOf.limit.paths
  obtain ⟨t,w⟩ := d (fun x => if e x a then stage e a x else app K bot)
  have v (f : Completion) (x : Data concrete z) (h : e x a) :
      valueAt concrete t f x.val = app (stage e a x) f := by
    change app (app t x.val) f = _
    rw [w,ite_eq_left h]
  have l (f r : Completion) (x : Data concrete z) (h : ¬e x a) :
      unchanged concrete r (valueAt concrete t f x.val) := by
    change app r (app (app t x.val) f) = app r (value BOT)
    rw [w,ite_eq_right h,k_apply,value_bot]
  refine ⟨t,?_,?_,?_⟩
  · intro f r h
    by_contra j
    rw [changed,show concrete.post .leastFixedPoint f = app Y f from rfl,limit k] at j
    obtain ⟨x,p,g⟩ := j
    rw [← v f x p] at g
    exact (changed ..).mpr g (h x)
  · intro f r x ih
    by_cases j : e x a
    · by_contra g
      rw [changed,v f x j,unfold] at g
      rcases g with g|⟨y,p,u,g⟩
      · exact g le_rfl
      rw [← v f y p] at g
      exact (changed ..).mpr g (ih y u)
    exact l f r x j
  intro f r
  obtain ⟨b,u⟩ := small_failure m.universeOf a f r (app r bot)
  refine ⟨b,fun x => (u x).trans ?_⟩
  by_cases j : e x a
  · rw [changed,v f x j]
    exact and_iff_right j
  exact iff_of_false (fun i => j i.1) (not_not.mpr (l f r x j))

theorem valid : premise.true concrete := by
  obtain ⟨z,h,a,_⟩ := intended.{0}
  exact (iff _).mpr ⟨z,h,realize h a⟩

theorem weaker (o : Ops A) (i : premise.true o) : Applying.premise.true o := by
  obtain ⟨z,h,_⟩ := (iff _).mp i
  exact (premise_iff _).mpr ⟨z,h⟩

end Recursion
end Applying
end Hstar.Observation.Completion.Reflection.FirstOrder
