module

import Hstar.Oracle.GraphDeduction
public import Hstar.Oracle.SequentNames

/-! # Pointwise application descends to the quotient of names -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Sequent.Forcing
open Filter
variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "hd" => (Shallow.Basis.hd B)
local notation "tl" => (Shallow.Basis.tl B)
local infixr:70 " ◆ " => (Shallow.Basis.dot B)
local notation "Q" => Cell U
variable {r : Cell U → Cell U → Prop} (c : Logic r)
  {a : Cell U} {x y z : U}

section
include c

theorem transEq (i : r a (Cell.eq x y)) (j : r a (Cell.eq y z)) :
    r a (Cell.eq x z) := by
  let q := Cell.eq hd (z ◆ tl)
  have e (t : U) : q.pull ((B).plug t) = Cell.eq t z := by
    rw [show q = Cell.eq hd (z ◆ tl) from rfl,Cell.eq_pull,Shallow.Basis.plug,
      (B).assoc,(B).hd_push,(B).tl_push,(B).right]
  rw [← e]
  apply c.replaceIn i
  rwa [e]

theorem compatible (f : U → U) (u : U)
    (h : ∀ t, u ◆ (B).plug t = f t) (i : r a (Cell.eq x y)) : r a (Cell.eq (f x) (f y)) := by
  let q := Cell.eq u (f y ◆ tl)
  have e (t : U) : q.pull ((B).plug t) = Cell.eq (f t) (f y) := by
    rw [show q = Cell.eq u (f y ◆ tl) from rfl,Cell.eq_pull,h,Shallow.Basis.plug,
      (B).assoc,(B).tl_push,(B).right]
  rw [← e]
  apply c.replaceIn i
  rw [e]
  exact c.identity _ _

theorem compatibleSub {u v : U} (i : r a (Cell.eq x y)) (j : r a (Cell.eq u v)) :
    r a (Cell.eq ((B).sub x u) ((B).sub y v)) := by
  apply transEq c (y := (B).sub y u)
  · apply compatible c (fun t => (B).sub t u) ((B).sub hd (u ◆ tl)) _ i
    intro t
    rw [(B).distribute,Shallow.Basis.plug,(B).hd_push,(B).assoc,(B).tl_push,(B).right]
  apply compatible c ((B).sub y) ((B).sub (y ◆ tl) hd) _ j
  intro t
  rw [(B).distribute,Shallow.Basis.plug,(B).hd_push,(B).assoc,(B).tl_push,(B).right]

end

namespace Chain
variable (w : Chain r)

def Same (x y : Name U) := w.Has fun i => Cell.eq (x i) (y i)

theorem symm {x y : Name U} (h : w.Same x y) : w.Same y x :=
  Eventually.mono h fun _ i => Graph.reverseEq w.logic i

def equiv : Setoid (Name U) where
  r := w.Same
  iseqv := {
    refl := fun _ => Eventually.of_forall fun _ => w.logic.identity _ _
    symm := w.symm
    trans := fun h k => (Eventually.and h k).mono fun _ i => transEq w.logic i.1 i.2
  }

abbrev Domain := Quotient w.equiv
def name := Quotient.mk w.equiv

theorem same (x y : Name U) : w.name x = w.name y ↔ w.Same x y :=
  ⟨Quotient.exact,fun h => @Quotient.sound _ w.equiv x y h⟩

def post (u : U) : w.Domain → w.Domain :=
  Quotient.map (Name.post u) fun _ _ h =>
    Eventually.mono h fun _ i => w.logic.congruence i u

def ap : w.Domain → w.Domain → w.Domain :=
  Quotient.map₂ Name.ap fun _ _ h _ _ k =>
    (Eventually.and h k).mono fun _ i => compatibleSub w.logic i.1 i.2

end Chain
end Hstar.Observation.Completion.Reflection.Sequent.Forcing
