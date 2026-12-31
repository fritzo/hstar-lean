module

public import Hstar.Oracle.FamilyRelation

/-! # Context extension and change of base for partial equivalences

Pairs need no canonical-form check. Only projections matter to the
relation on extended environments. Reindexing can use any program
respecting the relation, including one defined only on the source context.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Family
local notation "I" => Term.identity
local notation "U" => Finite.unc

def extend (g a : Ty) :=
  let values := push (first ◆ first) (first ◆ second)
  let left := second ◆ first
  let right := second ◆ second
  (g.pull (push left right)).both (a.pull (push values left))

def reindex (a : Ty) (t : Term) := a.pull (push first (t ◆ second))

def graph (t : Term) := push t I
def inst (a : Ty) (t : Term) := reindex a (graph t)

def Sub (s : Bundle) (g a : Ty) (t u : Term) :=
  Proves s ((Ty.paired.both g).sub (a.pull (push (t ◆ first) (u ◆ second))))

variable {g a c : Ty} {t u v : Term}
section
variable (m : Interprets o s) (d : core b ⊆ s)
include m d

theorem extend_iff (g a : Ty) (x y : A) :
    Rel o (extend g a) x y ↔ Rel o g (o.post second x) (o.post second y) ∧
      At o a (o.post second x) (o.post first x) (o.post first y) := by
  simp only [Rel,extend,Ty.both_iff m d,Ty.Has,m.push_at,m.dot,m.couple_first d,m.couple_second d]
  rfl

theorem extended (g a : Ty) (x y e f : A) :
    Rel o (extend g a) (couple o x e) (couple o y f) ↔ Rel o g e f ∧ At o a e x y := by
  rw [extend_iff m d,m.couple_first d,m.couple_first d,m.couple_second d,m.couple_second d]

theorem reindex_at (a : Ty) (t : Term) (e x y : A) :
    At o (reindex a t) e x y ↔ At o a (o.post t e) x y := by
  rw [At,reindex,Ty.Fiber,Ty.Has,m.push_at,m.dot,m.couple_first d,m.couple_second d]
  rfl

theorem inst_at (a : Ty) (t : Term) (e x y : A) :
    At o (inst a t) e x y ↔ At o a (couple o (o.post t e) e) x y := by
  rw [inst,reindex_at m d,graph,m.push_at,m.identity]

theorem Good.extend (h : Good o g a) : Partial (Rel o (Family.extend g a)) := by
  constructor
  · intro x y i
    obtain ⟨r,k⟩ := (extend_iff m d ..).mp i
    exact (extend_iff m d ..).mpr ⟨h.ctx.symm r,h.move r ((h.fiber (h.ctx.left r)).symm k)⟩
  intro x y z i j
  obtain ⟨r,k⟩ := (extend_iff m d ..).mp i
  obtain ⟨r',k'⟩ := (extend_iff m d ..).mp j
  exact (extend_iff m d ..).mpr ⟨h.ctx.trans r r',
    (h.fiber (h.ctx.left r)).trans k (h.move (h.ctx.symm r) k')⟩

end

def Context (s : Bundle) (g : Ty) :=
  ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s → Partial (Rel o g)

variable (d : core b ⊆ s) (j : wiring ⊆ s)
include d j

theorem sub_iff : Sub s g a t u ↔ ∀ {A : Type} [Nonempty A] {o : Ops A},
    Interprets o s → ∀ e e', Rel o g e e' → Rel o a (o.post t e) (o.post u e') := by
  rw [Sub,Ty.sub_iff d j]
  constructor
  · intro h A _ o m e e' k
    have p := h m (couple o e e') ((Ty.both_iff m d ..).mpr
      ⟨(Ty.paired_iff m d ..).mpr (by rw [m.couple_first d,m.couple_second d]),k⟩)
    rw [Ty.Has,m.push_at,m.dot,m.dot,m.couple_first d,m.couple_second d] at p
    exact p
  intro h A _ o m w k
  obtain ⟨r,l⟩ := (Ty.both_iff m d ..).mp k
  have p : Rel o g (o.post first w) (o.post second w) := by
    rw [Rel,(Ty.paired_iff m d ..).mp r]
    exact l
  rw [Ty.Has,m.push_at,m.dot,m.dot]
  exact h m _ _ p

omit j in
theorem Well.context (w : Well s g a) : Context s (extend g a) :=
  fun m => Good.extend m d (w m)

theorem Well.reindex (h : Well s a c) (i : Context s g) (k : Sub s g a t t) :
    Well s g (Family.reindex c t) := by
  intro A _ o m
  refine ⟨i m,?_,?_⟩
  · intro e p
    have r : At o (Family.reindex c t) e = At o c (o.post t e) :=
      funext fun _ => funext fun _ => propext (reindex_at m d ..)
    rw [r]
    exact (h m).fiber ((sub_iff d j).mp k m _ _ p)
  intro e e' x y p q
  exact (reindex_at m d ..).mpr
    ((h m).move ((sub_iff d j).mp k m _ _ p) ((reindex_at m d ..).mp q))

theorem Sub.forget (g a : Ty) : Sub s (extend g a) g second second :=
  (sub_iff d j).mpr fun m _ _ i => ((extend_iff m d ..).mp i).1

theorem Typed.var (g a : Ty) : Typed s (extend g a) (reindex a second) first :=
  (related_iff d j).mpr fun m _ _ i => (reindex_at m d ..).mpr ((extend_iff m d ..).mp i).2

theorem Related.reindex {w : Term} (h : Related s a c t u) (k : Sub s g a v w) :
    Related s g (Family.reindex c v) (t ◆ v) (u ◆ w) := by
  apply (related_iff d j).mpr
  intro A _ o m e e' i
  rw [reindex_at m d,m.dot,m.dot]
  exact (related_iff d j).mp h m _ _ ((sub_iff d j).mp k m _ _ i)

theorem Related.graph (h : Related s g a t u) :
    Sub s g (extend g a) (Family.graph t) (Family.graph u) := by
  apply (sub_iff d j).mpr
  intro A _ o m e f i
  rw [Family.graph,Family.graph,m.push_at,m.push_at,m.identity,m.identity,extended m d]
  exact ⟨i,(related_iff d j).mp h m _ _ i⟩

end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
