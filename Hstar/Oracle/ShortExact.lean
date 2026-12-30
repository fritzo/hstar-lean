module

import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.AuditLocalBasis
public import Hstar.Oracle.ShortBasis
import Hstar.Oracle.AuditLocalExact
import Hstar.Oracle.ShortLift

/-! # The two short combinators suffice in either direction
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Audit.Short
open Hstar.Algebra
local infixl:70 " ▹ " => Term.app
local notation "v(" t ")" => (Algebra.denote t : Open)
local notation "K" => v(Term.k)

theorem open_valid : Valid Open := by
  intro i
  have e := Basis.open_valid i
  have b (x : Open) : v(.b) ⬝ x = v(.s) ⬝ (K ⬝ x) := blue_eq ▸ blue_one x
  have z : v(.b) ⬝ v(.s) ⬝ K = v(.b) := by
    rw [b v(.s),← blue_eq]
    rfl
  match i with
  | 0 => simpa only [Basis.law,law,dot,Term.comp,act,blue_eq,flip_eq] using e
  | 1 => simpa only [Basis.law,law,dot,Term.comp,act,blue_eq,b K] using e
  | 2 =>
    simp only [law,dot,act,blue_eq,flip_eq]
    simp only [Basis.law,Term.comp,act,z] at e
    exact e
  | 3 => simpa only [Basis.law,law,dot,Term.comp,act,blue_eq,flip_eq,z] using e
  | 4 => exact e
  | 5 => exact e

theorem valid_iff (D : Type*) [CombinatoryAlgebra D] : Valid D ↔ Basis.Valid D := by
  refine ⟨Valid.long,fun h i => ?_⟩
  exact ((Basis.exact_iff ..).mpr ((closed_iff ..).mpr (open_valid i))).sound h

end Audit.Short

end Hstar.Observation.Completion.Reflection
