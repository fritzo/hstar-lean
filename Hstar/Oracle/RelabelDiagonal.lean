module

public import Hstar.Oracle.FourProbes
import Hstar.Oracle.WorkFiniteSeparator

/-! # Finite tests force even the completed diagonal to be fixed -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
open DataTerms (value value_app)
variable {ι : Type*} {F : (ι → Completion) → Completion}

open Reflection.Work.Signed.Native (finite_separator)
variable (h : Natural F)
include h
namespace Natural

theorem embedded (b : Behavior) : Fixes F (embed b) := by
  obtain ⟨t,rfl⟩ := Behavior.exists_term b
  exact h.finite t

theorem forces (x y z : Completion) (k : F (fun _ => x) = y)
    (j : F (fun _ => z) = z) (p : Behavior) (v : embed p •ₐ x = z) :
    embed p •ₐ y = z := by
  have w := h.ap (fun _ => embed p) (fun _ => x)
  simp only [v,j,k,show F (fun _ => embed p) = embed p from h.embedded p] at w
  exact w.symm

theorem fixes (x : Completion) : Fixes F x := by
  apply le_antisymm
  · by_contra h'
    obtain ⟨p,u,v⟩ := finite_separator h'
    have j := h.forces x _ _ rfl (h.embedded ⊥) p v
    exact Behavior.bot_ne_top (embedding.injective (j.symm.trans u))
  by_contra h'
  obtain ⟨p,u,v⟩ := finite_separator h'
  have j := h.forces x _ _ rfl (h.embedded (Top.top : Behavior)) p u
  exact Behavior.bot_ne_top (embedding.injective (v.symm.trans j))

theorem arbitrary (f : Completion) (xs : ι → Completion) :
    F (fun i => f •ₐ xs i) = f •ₐ F xs :=
  (h.ap (fun _ => f) xs).trans (congrArg (fun g => g •ₐ F xs) (h.fixes f))

end Natural

end Hstar.Observation.Completion.Relabel
