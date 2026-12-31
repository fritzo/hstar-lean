module

public import Hstar.Oracle.DependentFields

/-! # Dependent types as invariant partial equivalence relations

A context relates two environments. A family relates two values over one
environment. Relation membership is always an ordinary refinement of a
pair. An open term represents a section when it is related to itself on
every pair of related environments.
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

structure Partial (r : A → A → Prop) : Prop where
  symm : ∀ {x y}, r x y → r y x
  trans : ∀ {x y z}, r x y → r y z → r x z

variable {x y z : A} {r : A → A → Prop}

theorem Partial.left (p : Partial r) (h : r x y) : r x x := p.trans h (p.symm h)
theorem Partial.right (p : Partial r) (h : r x y) : r y y := p.trans (p.symm h) h

def Rel (o : Ops A) (g : Ty) (x y : A) := Ty.Has o g (couple o x y)

def At (o : Ops A) (a : Ty) (e x y : A) := a.Fiber o e (couple o x y)

/-- Equality in a fiber depends only on the equivalence class of its index. -/
structure Good (o : Ops A) (g a : Ty) : Prop where
  ctx : Partial (Rel o g)
  fiber : ∀ {e}, Rel o g e e → Partial (At o a e)
  move : ∀ {e e' x y}, Rel o g e e' → At o a e x y → At o a e' x y

def Well (s : Bundle) (g a : Ty) :=
  ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s → Good o g a

def outputs (t u : Term) := push (push (t ◆ first) (u ◆ second)) first

/-- The target is a formal inclusion on program pairs. -/
def Related (s : Bundle) (g a : Ty) (t u : Term) :=
  Proves s ((Ty.paired.both g).sub (a.pull (outputs t u)))

def Typed (s : Bundle) (g a : Ty) (t : Term) := Related s g a t t

variable {g a c : Ty} {t u v : Term}
variable (d : core b ⊆ s) (j : wiring ⊆ s)
include d j

theorem related_iff : Related s g a t u ↔ ∀ {A : Type} [Nonempty A] {o : Ops A},
    Interprets o s → ∀ e e', Rel o g e e' → At o a e (o.post t e) (o.post u e') := by
  rw [Related,Ty.sub_iff d j]
  constructor
  · intro h A _ o m e e' k
    have p := h m (couple o e e') ((Ty.both_iff m d ..).mpr
      ⟨(Ty.paired_iff m d ..).mpr (by rw [m.couple_first d,m.couple_second d]),k⟩)
    rw [Ty.Has,outputs,m.push_at,m.push_at,m.dot,m.dot,m.couple_first d,m.couple_second d] at p
    exact p
  intro h A _ o m w k
  obtain ⟨r,l⟩ := (Ty.both_iff m d ..).mp k
  have p : Rel o g (o.post first w) (o.post second w) := by
    rw [Rel,(Ty.paired_iff m d ..).mp r]
    exact l
  rw [Ty.Has,outputs,m.push_at,m.push_at,m.dot,m.dot]
  exact h m _ _ p

theorem equality (h : Well s g a) : Partial (Related s g a) := by
  constructor
  · intro t u i
    apply (related_iff d j).mpr
    intro A _ o m e e' k
    have p := h m
    exact (p.fiber (p.ctx.left k)).symm
      (p.move (p.ctx.symm k) ((related_iff d j).mp i m _ _ (p.ctx.symm k)))
  intro t u v i l
  apply (related_iff d j).mpr
  intro A _ o m e e' k
  have p := h m
  exact (p.fiber (p.ctx.left k)).trans ((related_iff d j).mp i m _ _ (p.ctx.left k))
    ((related_iff d j).mp l m _ _ k)

/-- A typed comparison only needs to be checked at identical environments. -/
theorem pointwise_iff (h : Well s g a) (q : Typed s g a u) :
    Related s g a t u ↔ ∀ {A : Type} [Nonempty A] {o : Ops A},
    Interprets o s → ∀ e, Rel o g e e → At o a e (o.post t e) (o.post u e) := by
  rw [related_iff d j]
  refine ⟨fun p _ _ _ m e k => p m e e k,?_⟩
  intro p A _ o m e e' k
  have r := (h m).ctx.left k
  exact ((h m).fiber r).trans (p m e r) ((related_iff d j).mp q m e e' k)

end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
