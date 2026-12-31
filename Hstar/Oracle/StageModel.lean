module

public import Hstar.Oracle.StageInduction
public import Hstar.Oracle.IndexedModel
import Hstar.Oracle.StageObservation
import Hstar.Oracle.CompletedLimits

/-! # One observer-independent representation for all fixed points

The same membership graph and the same program of stages suffice
for all input programs at once. Only the index of the changing
observations depends on the test.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
open Hstar.Membership.Relations
open Completion.Stages (stage limit unfold small_failure)
open DataTerms (value value_bot)
local notation "BOT" => embed (⊥ : Behavior)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)

theorem changed (r x : Completion) :
    ¬ unchanged concrete r x ↔ ¬ app r x ≤ app r BOT := by
  apply not_congr
  change app r x = app r (value .bottom) ↔ _
  rw [value_bot]
  exact ⟨Eq.le,fun i => le_antisymm i (app_mono le_rfl (embed_bot_le _))⟩

theorem realize_stages {z : Completion} (m : Witness concrete z) (d : Addresses z) :
    ∃ (a : Carrier concrete z) (t : Completion), Stages concrete z a t := by
  let e := edge concrete z
  have u := (laws_iff ..).mp m.2
  obtain ⟨a,k⟩ := u.limit.paths
  obtain ⟨t,h⟩ := d (stage e a)
  have v (f : Completion) (x : Carrier concrete z) :
      valueAt concrete t f x.val = app (stage e a x) f :=
    congrArg (fun w => app w f) (h x)
  refine ⟨a,t,?_,?_,?_⟩
  · intro f r
    apply not_iff_not.mp
    rw [changed,not_forall]
    have y : concrete.post .leastFixedPoint f = app Y f := rfl
    rw [y,limit k]
    exact exists_congr fun x => by rw [Classical.not_imp,changed,v]
  · intro f r x _ ih
    by_contra j
    rw [changed,v,unfold] at j
    rcases j with i|⟨y,b,l,i⟩
    · exact i le_rfl
    have a := ih y b l
    rw [v] at a
    exact (changed _ _).mpr i a
  intro f r
  obtain ⟨b,i⟩ := small_failure u a f r (app r BOT)
  have j : Named (table concrete z) (fun _ y => e y b) :=
    transport (u.comp (u.point b) u.rows) (by simp [e])
  obtain ⟨c,g⟩ := j
  refine ⟨c,fun x l => ?_⟩
  rw [g,changed,v]
  exact (i x).trans (and_iff_right l)

end Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
