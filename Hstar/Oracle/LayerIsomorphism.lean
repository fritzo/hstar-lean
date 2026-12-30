module

import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.LayerFold
import Hstar.Oracle.LayerFusion

/-! # The fold is the canonical change of data representation
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation.Layer
local notation "I" => embed (Algebra.denote Term.identity)

open DataTerms

namespace Shape

variable {a : Shape} {f g dec inv : Term} {x : Completion}

theorem constructor (a : Shape) (g : Term) (x : Completion) (m : x ∈ a.layer (a.data g)) :
    app (value g) x ∈ a.data g :=
  (generated a.regular.mono _).closed ⟨x,m,rfl⟩

namespace Checks

variable (h : a.Checks f dec)
include h

theorem convert_mem (g : Term) (m : x ∈ a.data f) :
    app (a.fold dec (value g)) x ∈ a.data g :=
  h.fold_mem (constructor a g) m

/-- The intermediate representation disappears on all source data. -/
theorem convert_compose (v : a.Checks g inv) (b : Completion) :
    app (a.restrictTo f) (comp (a.fold inv b) (a.fold dec (value g))) =
      app (a.restrictTo f) (a.fold dec b) :=
  h.fusion_on (constructor a g) (fun _ m => v.computation m)

theorem convert_back (v : a.Checks g inv) :
    app (a.restrictTo f) (comp (value (a.foldTerm inv f)) (value (a.foldTerm dec g))) =
      app (a.restrictTo f) I := by
  rw [value_fold,value_fold,h.convert_compose v,h.reconstruct]

theorem inverse (v : a.Checks g inv) (m : x ∈ a.data f) :
    app (a.fold inv (value f)) (app (a.fold dec (value g)) x) = x := by
  have e := (h.agree ..).mp (h.convert_back v) x m
  rwa [value_fold,value_fold,comp_apply,identity_apply] at e

def equiv (h : a.Checks f dec) (v : a.Checks g inv) : a.data f ≃ a.data g where
  toFun x := ⟨_,h.convert_mem g x.property⟩
  invFun y := ⟨_,v.convert_mem f y.property⟩
  left_inv x := Subtype.ext (h.inverse v x.property)
  right_inv y := Subtype.ext (v.inverse h y.property)

theorem equiv_at (v : a.Checks g inv) (x : a.data f) :
    (equiv h v x).val = app (value (a.foldTerm dec g)) x.val := by
  rw [value_fold]
  rfl

end Checks
end Shape

end Hstar.Observation.Completion.Generation.Layer
