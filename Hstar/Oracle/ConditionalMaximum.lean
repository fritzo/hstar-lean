module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.CompletedApplication

/-! # The greatest program strict in a parameter on the given domain and silent at a point -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local notation "K" => embed (Algebra.denote Term.k)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

namespace Cover
variable {X : Set Completion} {d x y : Completion}

/-- An experiment can be silenced on the whole domain and fails at x
even with its parameter maximized. -/
def Silenced (X : Set Completion) (x d : Completion) :=
  (∀ z ∈ X, d •ₐ BOT •ₐ z = BOT) ∧ d •ₐ TOP •ₐ x = BOT

def envelope (X : Set Completion) (x : Completion) :=
  ⨆ d : {t // Silenced X x t}, d.val

theorem dominated (h : Silenced X x d) : d ≤ envelope X x :=
  le_iSup (fun u : {t // Silenced X x t} => u.val) ⟨d,h⟩

theorem silent (X : Set Completion) (x : Completion) : Silenced X x (envelope X x) := by
  constructor
  · intro z i
    rw [envelope,iSup_app_left,iSup_app_left]
    exact le_antisymm (iSup_le fun d => (d.property.1 z i).le) (embed_bot_le _)
  rw [envelope,iSup_app_left,iSup_app_left]
  exact le_antisymm (iSup_le fun d => d.property.2.le) (embed_bot_le _)

def exceptionAt (X : Set Completion) (x : Completion) := envelope X x •ₐ TOP

theorem common (j : y ∈ X) : envelope X x •ₐ BOT ≤ exceptionAt X y := by
  let d := K •ₐ (envelope X x •ₐ BOT)
  have k : Silenced X y d := by
    constructor
    · intro z t
      unfold d
      rw [k_apply,(silent X x).1 z t]
    unfold d
    rw [k_apply,(silent X x).1 y j]
  have v := app_mono (dominated k) (le_refl TOP)
  unfold d at v
  rw [k_apply] at v
  exact v

/-- A point is programmatically distinguishable from x by a test that
can be turned off on the entire domain. -/
def DistinctAt (X : Set Completion) (x y : Completion) :=
  ∃ d, Silenced X x d ∧ d •ₐ TOP •ₐ y = TOP

theorem sees (h : DistinctAt X x y) : exceptionAt X x •ₐ y = TOP := by
  obtain ⟨d,k,v⟩ := h
  refine le_antisymm (le_embed_top _) ?_
  exact v.ge.trans (app_mono (app_mono (dominated k) (le_refl TOP)) (le_refl y))

end Cover

end Hstar.Observation.Completion.Relabel
