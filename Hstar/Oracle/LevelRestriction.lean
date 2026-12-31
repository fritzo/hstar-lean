module

public import Hstar.Oracle.UniverseCover
public import Hstar.Oracle.RowSelection
import Hstar.Oracle.LevelSelection
public import Hstar.Oracle.UniverseRestriction
import Hstar.Oracle.UniverseGraph

/-! # The operations themselves restrict to each universe

Take the tables induced on the universe by all named ambient tables.
The resulting stock again admits mixing and selection.
-/

@[expose] public section
namespace Hstar.Membership.Hierarchy
open Relations
universe u
variable {α : Type u} {e : Rel α} {ok : Rel α → Prop} {U : α}

def induce (e : Rel α) (U : α) (p : Rel α) : Rel (Part e U) := fun x y => p x.val y.val

def Restricted (e : Rel α) (ok : Rel α → Prop) (U : α) (p : Rel (Part e U)) :=
  ∃ q, ok q ∧ induce e U q = p

namespace Cover
variable (s : Cover e ok U) (h : SelectionLaws e ok)
include s h

theorem basis : Basis (part e U) (Restricted e ok U) := by
  refine ⟨?_,⟨_,h.rows,rfl⟩,fun a => ⟨_,h.point a.val,same fun _ _ => Subtype.val_inj⟩,?_,?_⟩
  · intro a b k
    apply Subtype.ext
    apply h.ext
    intro x
    exact ⟨fun i => (k ⟨x,s.trans _ a.property _ i⟩).mp i,
      fun i => (k ⟨x,s.trans _ b.property _ i⟩).mpr i⟩
  · rintro _ _ ⟨p,i,rfl⟩ ⟨q,j,rfl⟩
    exact ⟨_,h.nor i j,rfl⟩
  rintro _ _ ⟨p,i,rfl⟩ ⟨q,j,rfl⟩
  have r : ok (fun _ y => e y U) :=
    transport (h.comp (h.point U) h.rows) (by simp)
  refine ⟨_,h.cross (h.meet i r) j,same fun x y => ⟨?_,?_⟩⟩
  · exact fun ⟨z,⟨k,l⟩,m⟩ => ⟨⟨z,l⟩,k,m⟩
  exact fun ⟨z,k,m⟩ => ⟨_,⟨k,z.property⟩,m⟩

omit h in
theorem innerMix : Mix (part e U) := by
  intro a
  obtain ⟨b,i,j⟩ := s.mix _ a.property
  refine ⟨⟨b,i⟩,fun z => (j z.val).trans ⟨?_,?_⟩⟩
  · intro g w l
    obtain ⟨x,k,m⟩ := g _ l
    exact ⟨⟨x,s.trans _ a.property _ k⟩,k,m⟩
  intro g w l
  obtain ⟨x,k,m⟩ := g ⟨w,s.trans _ z.property _ l⟩ l
  exact ⟨x.val,k,m⟩

theorem innerSelection : Selection (part e U) (Restricted e ok U) := by
  rintro _ ⟨p,i,rfl⟩
  have r : ok (fun _ y => e y U) :=
    transport (h.comp (h.point U) h.rows) (by simp)
  obtain ⟨q,j,t,f⟩ := h.select (h.meet i r)
  refine ⟨induce e U q,⟨q,j,rfl⟩,⟨?_,fun _ _ k => (t.sub _ _ k).1,?_,?_⟩,?_⟩
  · intro x y k
    obtain ⟨z,l⟩ := t.hit _ _ ⟨k,y.property⟩
    exact ⟨⟨z,(t.sub _ _ l).2⟩,l⟩
  · exact fun _ _ _ k l => Subtype.ext (t.single _ _ _ k l)
  · exact fun _ _ z k l => t.minimal _ _ _ k ⟨l,z.property⟩
  intro a
  obtain ⟨b,l⟩ := f a.val
  have k : e b U := s.bounded h.universeOf j t.single l a.property fun y m => by
    obtain ⟨x,_,w⟩ := (l _).mp m
    exact (t.sub x y w).2
  refine ⟨⟨b,k⟩,fun y => (l y.val).trans ⟨?_,?_⟩⟩
  · exact fun ⟨x,m,w⟩ => ⟨⟨x,s.trans _ a.property _ m⟩,m,w⟩
  exact fun ⟨x,m,w⟩ => ⟨x.val,m,w⟩

theorem smaller : SelectionLaws (part e U) (Restricted e ok U) := by
  obtain ⟨a,i,⟨b,j,k⟩,l⟩ := s.infinite
  refine ⟨s.basis h,⟨⟨a,i⟩,⟨⟨b,s.trans _ i _ j⟩,j,fun _ => k _⟩,?_⟩,
    s.innerMix,s.innerSelection h⟩
  intro x m
  obtain ⟨y,n,g⟩ := l _ m
  exact ⟨⟨y,s.trans _ i _ n⟩,n,fun z => (g z.val).trans (or_congr Iff.rfl Subtype.val_inj)⟩

end Cover

theorem inner_laws (h : SelectionLaws e ok) (g : passes e U) :
    SelectionLaws (part e U) (Restricted e ok U) :=
  ((cover_iff h U).mpr g).smaller h

theorem inner_zfc (h : SelectionLaws e ok) (g : passes e U) : ZFC (part e U) :=
  (inner_laws h g).universeOf.zfc

end Hstar.Membership.Hierarchy
