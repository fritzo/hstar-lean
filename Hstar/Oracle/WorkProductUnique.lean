module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.FiniteConversion
public import Hstar.Oracle.UniqueFix
import Hstar.Oracle.MergeSwitch

/-! # Independent product recursions split least solutions and uniqueness
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Fusion
local infixr:60 " ◆ " => comp
local infixl:70 " ▹ " => app
local notation "bot" => Completion.embed (⊥ : Behavior)
local notation "top" => Completion.embed (Top.top : Behavior)
local notation "Y" => Completion.embed (Algebra.denote Term.leastFixedPoint)
local notation "K" => Completion.embed (Algebra.denote Term.k)
local notation "B" => Completion.embed (Algebra.denote Term.b)
local notation "S" => Completion.embed (Algebra.denote Term.s)
variable {f g r : Completion}
open Shallow.Basis (concrete hd_pair tl_pair)
open Formal (push first second)
open DataTerms (value value_comp)
local notation "v(" x ")" => value x
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl

def parallel (x y : Term) := push (.comp x first) (.comp y second)

theorem parallel_at (x y : Term) (z : Completion) :
    v(parallel x y) ▹ z = pair (v(x) ▹ (hd ▹ z)) (v(y) ▹ (tl ▹ z)) := by
  rw [parallel,Merge.pair_at,value_comp,value_comp,comp_apply,comp_apply,
    Merge.value_first,Merge.value_second]

theorem components (x y : Term) {z : Completion} (e : v(parallel x y) ▹ z = z) :
    v(x) ▹ (hd ▹ z) = hd ▹ z ∧ v(y) ▹ (tl ▹ z) = tl ▹ z := by
  rw [parallel_at] at e
  exact ⟨(hd_pair ..).symm.trans (congrArg (app hd) e),
    (tl_pair ..).symm.trans (congrArg (app tl) e)⟩

theorem combine (x y : Term) {u w : Completion} (i : v(x) ▹ u = u) (j : v(y) ▹ w = w) :
    v(parallel x y) ▹ (pair u w) = pair u w := by
  rw [parallel_at,hd_pair,tl_pair,i,j]

theorem pair_least (x y : Term) :
    Y ▹ v(parallel x y) = pair (Y ▹ v(x)) (Y ▹ v(y)) := by
  have e := (UniqueFix.unfold v(parallel x y)).symm
  obtain ⟨a,b⟩ := components x y e
  refine le_antisymm (Y_le (combine x y (UniqueFix.unfold _).symm (UniqueFix.unfold _).symm).le) ?_
  have h := e
  rw [parallel_at,a,b] at h
  exact (app_mono (app_mono le_rfl (Y_le a.le)) (Y_le b.le)).trans_eq h

theorem conjunction (x y : Term) :
    UniqueFix v(parallel x y) ↔ UniqueFix v(x) ∧ UniqueFix v(y) := by
  constructor
  · intro h
    constructor <;> apply UniqueFix.iff_fixed.mpr <;> refine ⟨_,(UniqueFix.unfold _).symm,?_⟩
    · intro z e
      have a := h.solve (combine x y e (UniqueFix.unfold _).symm)
      rw [pair_least] at a
      exact (hd_pair ..).symm.trans ((congrArg (app hd) a).trans (hd_pair ..))
    intro z e
    have a := h.solve (combine x y (UniqueFix.unfold _).symm e)
    rw [pair_least] at a
    exact (tl_pair ..).symm.trans ((congrArg (app tl) a).trans (tl_pair ..))
  rintro ⟨a,b⟩
  apply UniqueFix.iff_fixed.mpr
  refine ⟨_,(UniqueFix.unfold _).symm,fun z e => ?_⟩
  obtain ⟨u,w⟩ := components x y e
  change v(parallel x y) ▹ z = z at e
  rw [parallel_at,u,w,a.solve u,b.solve w] at e
  rw [pair_least]
  exact e.symm

end Fusion

end Hstar.Observation.Completion.Reflection.Work
