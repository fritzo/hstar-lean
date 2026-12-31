module

public import Hstar.Oracle.FourProbes
import Hstar.Oracle.MergeSwitch
import Hstar.Oracle.RelabelCountable
import Hstar.Oracle.RelabelDiagonal

/-! # Any family indexed by programs admits only projections as natural operations -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
open DataTerms (value value_app)
variable {ι : Type*} {F : (ι → Completion) → Completion}

open Shallow.Basis (hd_pair tl_pair)

theorem discriminate {x y : Completion} (k : x ≠ y) :
    ∃ (p : Completion) (b : Bool),
      p •ₐ x = (if b then TOP else BOT) ∧ p •ₐ y = (if b then BOT else TOP) := by
  by_cases h : x ≤ y
  · obtain ⟨p,z,w⟩ := (Reflection.separated_iff y x).mpr (fun j => k (le_antisymm h j))
    exact ⟨p,false,w,z⟩
  obtain ⟨p,z,w⟩ := (Reflection.separated_iff x y).mpr h
  exact ⟨p,true,z,w⟩

namespace Natural
variable (h : Natural F)
include h

/-- A countable conclusion about just two choices suffices here. -/
theorem coincide {x y : ι → Completion} (e : F x = F y) : ∃ i, x i = y i := by
  by_contra! n
  choose p b l r using fun i => discriminate (n i)
  obtain ⟨j,hj⟩ := (h.reindex b).index
  have w := (h.ap p x).trans ((congrArg (app (F p)) e).trans (h.ap p y).symm)
  rw [funext l,funext r] at w
  have a := hj (fun d => if d then TOP else BOT)
  have c := hj (fun d => if d then BOT else TOP)
  have bad := a.symm.trans (w.trans c)
  cases j
  · exact Behavior.bot_ne_top (embedding.injective bad)
  exact Behavior.bot_ne_top (embedding.injective bad.symm)

theorem single (x : ι → Completion) : ∃ i, F x = x i :=
  h.coincide (x := fun _ => F x) (y := x) (h.fixes _)

theorem joint (x y : ι → Completion) : ∃ i, F x = x i ∧ F y = y i := by
  obtain ⟨i,hi⟩ := h.single (fun i => pair (x i) (y i))
  have a := h.left (fun i => pair (x i) (y i))
  have b := h.right (fun i => pair (x i) (y i))
  simp only [Reflection.Merge.value_first,Reflection.Merge.value_second,hd_pair,tl_pair,hi] at a b
  exact ⟨i,a,b⟩

theorem projection {label : ι → Completion} (j : Function.Injective label) :
    ∃ i, ∀ x, F x = x i := by
  obtain ⟨i,k⟩ := h.single label
  refine ⟨i,fun x => ?_⟩
  obtain ⟨r,u,v⟩ := h.joint label x
  rwa [j (u.symm.trans k)] at v

end Natural

end Hstar.Observation.Completion.Relabel
