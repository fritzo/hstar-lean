module

public import Hstar.Oracle.RefinementLogic

/-! # Families, contexts and substitution

A family is an ordinary refinement of pairs. Its first field is the value,
its second the environment. Context extension includes an eta test, so
all of its members really are pairs. Open sections compile to inclusion
between two closed refinements.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Ty
local notation "I" => Term.identity
local notation "U" => Finite.unc
local infixr:50 " ⇛ " => Ty.arr

def Fiber (a : Ty) (o : Ops A) (e x : A) := Has o a (couple o x e)

def implies (a c : Ty) := (a.both c.compl).compl
def paired := equal (push first second) I
def extend (g a : Ty) := paired.both ((pull second g).both a)
def weaken (a : Ty) := pull first a
def reindex (a : Ty) (u : Term) := pull (push first (u ◆ second)) a
def graph (t : Term) := push t I
def inst (a : Ty) (u : Term) := a.reindex (graph u)

variable {g a c : Ty} {t u : Term}
section
variable (m : Interprets o s) (d : core b ⊆ s)
include m d

theorem implies_iff (a c : Ty) (x : A) :
    Has o (a.implies c) x ↔ (Has o a x → Has o c x) := by
  rw [implies,compl_iff m d,both_iff m d,compl_iff m d,not_and,not_not]

theorem paired_iff (w : A) :
    Has o paired w ↔ couple o (o.post first w) (o.post second w) = w := by
  rw [paired,equal_iff m d,m.push_at,m.identity]

theorem extend_at (g a : Ty) (e x : A) :
    Has o (g.extend a) (couple o x e) ↔ Has o g e ∧ a.Fiber o e x := by
  rw [extend,both_iff m d,paired_iff m d,both_iff m d,Has,m.couple_first d,m.couple_second d,
    and_iff_right rfl]
  rfl

theorem extend_iff (g a : Ty) (w : A) :
    Has o (g.extend a) w ↔ ∃ e x, Has o g e ∧ a.Fiber o e x ∧ couple o x e = w := by
  constructor
  · intro h
    have j := (paired_iff m d _).mp (((both_iff m d ..).mp h).1)
    have k := (extend_at m d g a _ _).mp (j.symm ▸ h)
    exact ⟨_,_,k.1,k.2,j⟩
  rintro ⟨e,x,i,k,rfl⟩
  exact (extend_at m d ..).mpr ⟨i,k⟩

theorem weaken_at (a : Ty) (e x : A) : a.weaken.Fiber o e x ↔ Has o a x := by
  rw [weaken,Fiber,Has,m.couple_first d]

theorem reindex_at (a : Ty) (u : Term) (e x : A) :
    (a.reindex u).Fiber o e x ↔ a.Fiber o (o.post u e) x := by
  rw [reindex,Fiber,Has,m.push_at,m.dot,m.couple_first d,m.couple_second d]
  rfl

theorem inst_at (a : Ty) (u : Term) (e x : A) :
    (a.inst u).Fiber o e x ↔ a.Fiber o (couple o (o.post u e) e) x := by
  rw [inst,reindex_at m d,graph,m.push_at,m.identity]

end

/-- A typed substitution sends every environment into its target context. -/
def Maps (s : Bundle) (g a : Ty) (t : Term) := Proves s (g.sub (pull t a))

/-- A formal Horn derivability judgment for an open term. -/
def Section (s : Bundle) (g a : Ty) (t : Term) := Maps s g a (graph t)

variable (d : core b ⊆ s) (j : wiring ⊆ s)
include d j

theorem maps_iff :
    Maps s g a t ↔ ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s →
      ∀ e, Has o g e → Has o a (o.post t e) := sub_iff d j _ _

theorem section_iff :
    Section s g a t ↔ ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s →
      ∀ e, Has o g e → a.Fiber o e (o.post t e) := by
  rw [Section,maps_iff d j]
  constructor
  · intro h A _ o m e i
    have r := h m e i
    rw [graph,m.push_at,m.identity] at r
    exact r
  intro h A _ o m e i
  rw [graph,m.push_at,m.identity]
  exact h m e i

theorem Maps.identity (g : Ty) : Maps s g g I := by
  apply (maps_iff d j).mpr
  intro A _ o m e i
  rwa [m.identity]

theorem Maps.comp (f : Maps s g a t) (k : Maps s a c u) : Maps s g c (u ◆ t) := by
  apply (maps_iff d j).mpr
  intro A _ o m e i
  rw [m.dot]
  exact (maps_iff d j).mp k m _ ((maps_iff d j).mp f m _ i)

theorem Maps.forget (g a : Ty) : Maps s (g.extend a) g second := by
  apply (maps_iff d j).mpr
  intro A _ o m w h
  obtain ⟨e,x,i,_,rfl⟩ := (extend_iff m d ..).mp h
  rwa [m.couple_second d]

theorem Section.var (g a : Ty) : Section s (g.extend a) (a.reindex second) first := by
  apply (section_iff d j).mpr
  intro A _ o m w h
  obtain ⟨e,x,_,i,rfl⟩ := (extend_iff m d ..).mp h
  rwa [reindex_at m d,m.couple_first d,m.couple_second d]

theorem Section.reindex (f : Maps s g a t) (k : Section s a c u) :
    Section s g (c.reindex t) (u ◆ t) := by
  apply (section_iff d j).mpr
  intro A _ o m e i
  rw [reindex_at m d,m.dot]
  exact (section_iff d j).mp k m _ ((maps_iff d j).mp f m _ i)

theorem Section.intro (f : Maps s g a t) (k : Section s g (c.reindex t) u) :
    Maps s g (a.extend c) (push u t) := by
  apply (maps_iff d j).mpr
  intro A _ o m e i
  rw [m.push_at,extend_at m d]
  exact ⟨(maps_iff d j).mp f m _ i,(reindex_at m d ..).mp ((section_iff d j).mp k m _ i)⟩

end Ty
end Hstar.Observation.Completion.Reflection.FirstOrder
