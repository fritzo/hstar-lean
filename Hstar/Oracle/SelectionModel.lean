module

import Hstar.Oracle.RowModel
public import Hstar.Oracle.IndexedSelection
public import Hstar.Oracle.IndexedModel
public import Hstar.Oracle.ClassDomain
import Hstar.Oracle.ClassModel
import Hstar.Oracle.RowSelectionModel
import Hstar.Oracle.WorkExactImage

/-! # Countable realization of the selection laws -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
open Hstar.Membership Hstar.Membership.Classes Hstar.Membership.Relations
namespace Selection
variable {A : Type}

universe u

def Good (e : Rel A) (c : A → Rel A) :=
  Models e c stockLaws ∧ ∀ p, holds e p ↔ holds (belongs Domain.mem.{u}) p

theorem transport {B : Type} {e : Rel A} {c : A → Rel A} {r : Rel B} {d : B → Rel B}
    (f : A ≃ B) (h : ∀ x y, r (f x) (f y) ↔ e x y)
    (k : ∀ i x y, d (f i) (f x) (f y) ↔ c i x y) (g : Good.{u} e c) : Good.{u} r d := by
  have m (p : Rule 0) : p.trueAt r d Fin.elim0 ↔ p.trueAt e c Fin.elim0 := by
    have u := Rule.transport f h k Fin.elim0 p
    rwa [show f ∘ (Fin.elim0 : Fin 0 → A) = Fin.elim0 by funext a; exact a.elim0] at u
  exact ⟨fun p l => (m p).mpr (g.1 p l),fun p =>
    ((Rule.ofFormula_iff _ d _ p).symm.trans (m _)).trans
      ((Rule.ofFormula_iff ..).trans (g.2 p))⟩

theorem wellFoundedPresentation :
    ∃ (e : Rel ℕ) (c : ℕ → Rel ℕ), WellFounded e ∧ Good.{u} e c := by
  obtain ⟨r,wf,_,k⟩ := Domain.elementary.{u}
  have h : models r Rows.theory := fun p i => (k p).mpr (Rows.model p i)
  have u := (Rows.theory_iff r).mp h
  have l := u.universeOf
  obtain ⟨i,t⟩ := l.zfc.infinite
  have : Infinite (Sets r) := Infinite.of_injective i t
  obtain ⟨_⟩ := nonempty_denumerable (Sets r)
  let f := Denumerable.eqv (Sets r)
  let c (j : Sets r) (x y : Sets r) := Rows.Cell r (f j) x.val y.val
  have n : Named c = Rows.Named r := by
    funext p
    apply propext
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨_,fun _ _ => Iff.rfl⟩
    rintro ⟨v,w⟩
    obtain ⟨j,rfl⟩ := f.surjective v
    exact ⟨j,same w⟩
  have g : Good.{u} (belongs r) c := by
    refine ⟨(iff ..).mpr ?_,fun p => ((restriction p r).symm.trans
      (k _)).trans (restriction p Domain.mem.{u})⟩
    rw [n]
    exact ⟨l.toBasis,l.limit,l.mix,Rows.selection u ((Rows.selectRule_iff _).mp
      ((k _).mpr Rows.model_select))⟩
  refine ⟨fun a b => belongs r (f.symm a) (f.symm b),
    fun a b z => c (f.symm a) (f.symm b) (f.symm z),InvImage.wf (fun x => (f.symm x).val) wf,
    transport f ?_ ?_ g⟩
  · simp
  simp

theorem presentation : ∃ (e : Rel ℕ) (c : ℕ → Rel ℕ), Good.{u} e c := by
  obtain ⟨e,c,_,h⟩ := wellFoundedPresentation.{u}
  exact ⟨e,c,h⟩

theorem intended :
    ∃ z, accepts concrete z (point concrete z) ∧ Addresses z ∧
      Good.{0} (edge concrete z) (table concrete z) := by
  obtain ⟨e,c,g⟩ := presentation.{0}
  obtain ⟨z,f,u,i,j,k⟩ := realize (DataPrograms.iterates Shallow.Splits.identity) e c 0
  exact ⟨z,i,u,transport f j k g⟩

end Selection
end Hstar.Observation.Completion.Reflection.FirstOrder.Indexed
