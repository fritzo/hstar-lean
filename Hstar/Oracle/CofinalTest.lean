module

public import Hstar.Oracle.ScaleTest
public import Hstar.Oracle.CofinalUniverse

/-! # Mark an unbounded class of levels with a callable table -/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Indexed.Graded
open Hstar.Membership Hstar.Membership.Hierarchy Hstar.Membership.Relations
variable {A : Type} (e : Rel A) (c : A → Rel A)

def reaches : Rule 1 := .all (.ex (.meet (.mem 1 0) (.entry 2 0 0)))
def unbounded : Rule 1 := (test true).meet reaches
def request := unbounded.ex

theorem unbounded_iff (h : Basis e (Named c)) (v : Fin 1 → A) :
    unbounded.trueAt e c v ↔
      (SelectionLaws e (Named c) ∧ ∀ u, c (v 0) u u → passes e u) ∧
        Cofinal e (fun u => c (v 0) u u) := by
  rw [unbounded,Rule.trueAt,test_iff _ _ _ _ h,scales_iff]
  exact and_congr Iff.rfl (forall_congr' fun _ => Rule.true_ex ..)

theorem request_valid (h : Basis e (Named c)) :
    request.trueAt e c Fin.elim0 ↔ SelectionLaws e (Named c) ∧ holds e cofinal := by
  rw [request,Rule.true_ex,cofinal_iff]
  constructor
  · rintro ⟨p,k⟩
    obtain ⟨⟨g,m⟩,n⟩ := (unbounded_iff _ _ h _).mp k
    refine ⟨g,fun x => ?_⟩
    obtain ⟨y,i,j⟩ := n x
    exact ⟨y,i,m y j⟩
  rintro ⟨g,m⟩
  obtain ⟨p,k⟩ := named_levels g.universeOf
  refine ⟨p,(unbounded_iff _ _ h _).mpr ?_⟩
  simp only [Fin.cases_zero,k]
  exact ⟨⟨g,fun _ => id⟩,m⟩

/-- The marked class is too large even to be contained in one set. -/
def proper : Rule 1 := .all (.ex (.meet (.entry 2 0 0) (.neg (.mem 0 1))))

theorem proper_iff (v : Fin 1 → A) :
    proper.trueAt e c v ↔ ∀ x, ∃ u, c (v 0) u u ∧ ¬e u x :=
  forall_congr' fun _ => Rule.true_ex ..

theorem proper_of (h : Basis e (Named c)) (v : Fin 1 → A) (k : unbounded.trueAt e c v) :
    proper.trueAt e c v := by
  obtain ⟨⟨g,_⟩,n⟩ := (unbounded_iff _ _ h _).mp k
  exact (proper_iff ..).mpr (n.proper g.universeOf)

end Hstar.Observation.Completion.Reflection.FirstOrder.Indexed.Graded
