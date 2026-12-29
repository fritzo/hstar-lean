module

import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.HornFamilies
public import Hstar.Oracle.ScottCases
import Hstar.Oracle.GeneratedSemantics

/-! # The type constructor decodes partially applied arrows

The domain argument can be read back by the existing pair binder A.
This gives case equations, hence full second-order semantics, for an orbit
of partially applied function-space constructors.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Shallow.Splits

local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "R" => embed (Algebra.denote Term.inr)
local notation "Arr" => embed (Algebra.denote Term.typeArrow)

private theorem arr_at (a r s x : Completion) :
    app (app (app (app Arr a) r) s) x = app r (app s (app a x)) := by
  approximate_completion
  exact TypeConstruction.arrow_apply _ _ _ _

/-- Read back any domain, including ones that are not closures. -/
theorem arrow_domain (a : Completion) : app A (app Arr a) = a := by
  apply le_antisymm
  · apply (Horn.admissible_iff _ _).mpr
    intro r s h
    apply le_of_app_le
    intro x
    rw [arr_at, ← comp_apply]
    exact (app_mono h le_rfl).trans_eq (identity_apply _)
  have pair := (Horn.admissible_iff _ _).mp (le_refl (app A (app Arr a))) I I
    (Basis.concrete.left I).le
  apply le_of_app_le
  intro x
  have le := app_mono pair (le_refl x)
  rwa [arr_at, identity_apply, identity_apply] at le

/-- Any retraction transports the constructor equations. The decoder
observes one layer, so the child is returned unchanged. -/
theorem transport {z s k r t : Completion} (h : Splits z s k) (hr : comp r t = I) :
    Splits (app t z) (comp t s) (comp k r) := by
  constructor
  · rw [comp_apply, ← comp_apply r, hr, identity_apply, h.seed]
  apply ext_app
  intro x
  rw [comp_apply, comp_apply, comp_apply, ← comp_apply r, hr, identity_apply, ← comp_apply k, h.next]

theorem arrow_cases : Splits (app Arr K) (comp Arr R) A := by
  constructor
  · exact arrow_domain _
  apply ext_app
  intro x
  rw [comp_apply, comp_apply, arrow_domain]

theorem arrow_translation {V : Completion → Prop} (h : Uniform V)
    {q : Power.Pred []} (p : Power.Deriv .full q) :
    V (transPred (Enumerated.language (app Arr K) (comp Arr R) (fold A)) q) :=
  translation h arrow_cases p

theorem arrow_faithful (q : Power.Pred []) :
    Basis.Valid (transPred (Enumerated.language (app Arr K) (comp Arr R) (fold A)) q) ↔
      Power.Holds (Γ := []) (fun v => nomatch v) q :=
  arrow_cases.faithful q

end Hstar.Observation.Completion.Shallow.Splits
