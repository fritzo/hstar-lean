module

public import Hstar.Oracle.QLess
import Mathlib.Order.Preorder.Finite

/-! # Finite support for programs with finitely many possible results -/

@[expose] public noncomputable section

namespace Hstar.QLess

open Observation Observation.Behavior TestingLogic

/-- A single finite subtable suffices for every comparison with this
right side. Only the results on finite subtables need have finite range. -/
theorem finite_support (R : Table) (a : OTerm)
    (hf : (Set.range fun F : Sub R => OTerm.interp (approx R F) a).Finite) :
    ∃ F : Sub R, meaning R a = meaning F.val a := by
  let g := fun F : Sub R => OTerm.interp (approx R F) a
  obtain ⟨_, ⟨F, rfl⟩, hF⟩ := hf.exists_maximal (Set.range_nonempty g)
  refine ⟨F, le_antisymm (iSup_le fun G => ?_) (meaning_mono F.property a)⟩
  obtain ⟨H, hFH, hGH⟩ := directed_approx R F G
  refine le_iSup_of_le (⟨F.val, Set.Subset.rfl⟩ : Sub F.val) ?_
  exact (Completion.embed_le_iff _ _).mpr ((OTerm.interp_mono hGH a).trans
    (hF (Set.mem_range_self H) (OTerm.interp_mono hFH a)))

theorem cast_support (R : Table) (a : OTerm) (f : Behavior)
    (hf : (Set.range (app f)).Finite) :
    ∃ F : Sub R, meaning R (.app (.const f) a) = meaning F.val (.app (.const f) a) := by
  apply finite_support
  refine hf.subset ?_
  rintro _ ⟨F, rfl⟩
  exact ⟨OTerm.interp (approx R F) a, rfl⟩

local notation "TOP" => (Top.top : Behavior)

theorem semi_support (R : Table) (a : OTerm) :
    ∃ F : Sub R, meaning R (.app (.const rawSemi) a) =
      meaning F.val (.app (.const rawSemi) a) := by
  apply cast_support
  refine (show Set.Finite ({⊥, Algebra.denote .identity, TOP} : Set Behavior) by simp).subset ?_
  rintro _ ⟨x, rfl⟩
  exact isSemi_rawSemi x

theorem bool_support (R : Table) (a : OTerm) :
    ∃ F : Sub R, meaning R (.app (.const boolCast) a) =
      meaning F.val (.app (.const boolCast) a) := by
  apply cast_support
  refine (show Set.Finite ({⊥, Algebra.denote .k, falseSelector, TOP} : Set Behavior)
    by simp).subset ?_
  rintro _ ⟨x, rfl⟩
  exact (boolCast_fixed_iff _).mp (boolCast_idempotent x)

end Hstar.QLess
