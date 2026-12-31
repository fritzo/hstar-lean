module

import Hstar.Oracle.CallbackModel
public import Hstar.Oracle.IndexedModel
public import Hstar.Oracle.ClassDomain
import Hstar.Oracle.RowModel
import Hstar.Oracle.ClassModel
import Hstar.Oracle.WorkExactImage

/-! # One closed assertion of an indexed table algebra suffices

The realization transfers the whole intended set theory at once.
The stock uses the same data as the sets, with a different observer.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
open Hstar.Membership Hstar.Membership.Classes Hstar.Membership.Relations
open Work (Proves Certified)

theorem realize_rows {r : Rel ℕ} (h : models r Rows.theory) (A : DataPrograms (Sets r)) :
    ∃ z, Witness concrete z ∧ Addresses z ∧ ∀ p, holds (edge concrete z) p ↔ holds (belongs r) p := by
  have u := ((Rows.theory_iff r).mp h).universeOf
  obtain ⟨i,t⟩ := u.zfc.infinite
  have : Infinite (Sets r) := Infinite.of_injective i t
  obtain ⟨_⟩ := nonempty_denumerable (Sets r)
  let d := Denumerable.eqv (Sets r)
  let c (j : Sets r) (x y : Sets r) := Rows.Cell r (d j) x.val y.val
  have k : Named c = Rows.Named r := by
    funext p
    apply propext
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨_,fun _ _ => Iff.rfl⟩
    rintro ⟨v,l⟩
    obtain ⟨j,rfl⟩ := d.surjective v
    exact ⟨j,same l⟩
  exact realize_model A _ c (i 0) (k.symm ▸ u)

theorem intended :
    ∃ z, Witness concrete z ∧ Addresses z ∧
      ∀ p, holds (edge concrete z) p ↔ holds (belongs Domain.mem.{0}) p := by
  obtain ⟨r,_,_,k⟩ := Domain.elementary.{0}
  have h : models r Rows.theory := fun p i => (k p).mpr (Rows.model p i)
  obtain ⟨i,t⟩ := (Rows.zfc h).infinite
  have : Infinite (Sets r) := Infinite.of_injective i t
  obtain ⟨_⟩ := nonempty_denumerable (Sets r)
  obtain ⟨z,m,w,e⟩ := realize_rows h (Callbacks.reindex
    (DataPrograms.iterates Shallow.Splits.identity) (Denumerable.eqv (Sets r)))
  exact ⟨z,m,w,fun p => (e p).trans (((restriction p r).symm.trans
    (k _)).trans (restriction p Domain.mem.{0}))⟩

theorem sound (b : Bool) : Certified (theory b premise) := by
  obtain ⟨z,h,_⟩ := intended
  exact certified.mpr ((premise_iff concrete).mpr ⟨z,h⟩)

theorem zfc (b : Bool) (p : Sentence) :
    let goal := Proves (theory b premise) (claim (conclusion p))
    (ZFC.Derivation p → goal) ∧ (goal → holds (belongs Domain.mem.{0}) p) := by
  refine ⟨translate b,fun d => ?_⟩
  obtain ⟨z,m,_,k⟩ := intended
  exact (k p).mp (((conclusion_iff concrete p).mp (claim_iff.mp (d.sound (sound b)))).2 z m)

end Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
