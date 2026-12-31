module

public import Hstar.Oracle.FamilyRelation

/-! # Lowering typed equality to program equality

A family needs two operations to test equality, and a context needs
one enumeration of the related pairs. A common witness drives both
inputs. Only the outer test is required to be an eraser.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {o : Ops A} {s : Bundle} {b : Bool}
namespace Family
local notation "I" => Term.identity
local notation "U" => Finite.unc
namespace Presentation
local notation "K" => Term.k
variable {g a c : Ty} {f h t u : Term}

def row (o : Ops A) (e x y : A) := couple o (couple o x y) e

def Check (o : Ops A) (a : Ty) (t u : Term) :=
  ∀ e x y, At o a e x y ↔ o.post t (row o e x y) = o.post u (row o e x y)

structure Inputs where
  gate : Term
  left : Term
  right : Term

def Mask (o : Ops A) (p : A) := p = o.const I ∨ ∀ x y, o.ap p x = o.ap p y

structure Names (o : Ops A) (g : Ty) (p : Inputs) : Prop where
  mask : ∀ i, Mask o (o.post p.gate i)
  covers : ∀ x y, Rel o g x y ↔
    ∃ i, o.post p.gate i = o.const I ∧ o.post p.left i = x ∧ o.post p.right i = y

def run (p : Inputs) (f h t : Term) :=
  pointwise p.gate (t ◆ push (push (f ◆ p.left) (h ◆ p.right)) p.left)

variable (m : Interprets o s) (d : core b ⊆ s) {p : Inputs}
include m

theorem erase {z x y : A} (k : Mask o z) :
    o.ap z x = o.ap z y ↔ (z = o.const I → x = y) := by
  have i (w : A) : o.ap (o.const I) w = w := (m.post I w).symm.trans (m.identity w)
  constructor
  · rintro a rfl
    rwa [i,i] at a
  intro e
  exact k.elim (fun j => congrArg (o.ap _) (e j)) (fun j => j x y)

theorem run_iff (n : Names o g p) (k : Check o a t u) (f h : Term) :
    (∀ z, o.post (run p f h t) z = o.post (run p f h u) z) ↔
    ∀ e e', Rel o g e e' → At o a e (o.post f e) (o.post h e') := by
  simp only [run,m.sub,m.dot,m.push_at,erase m (n.mask _),k _ _ _,row]
  constructor
  · intro j e e' i
    obtain ⟨v,r,rfl,rfl⟩ := (n.covers _ _).mp i
    exact j v r
  exact fun v z i => v _ _ ((n.covers _ _).mpr ⟨z,i,rfl,rfl⟩)

omit m
variable (j : wiring ⊆ s)
include d j

theorem pointwise_iff (x y : Term) : Proves s (.eq x y) ↔
    ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s → ∀ z, o.post x z = o.post y z := by
  constructor
  · intro e A _ o m z
    rw [m.post,m.post,m.eq e]
  intro k
  let q : Form 0 := .all (.eq (.post x (.var 0)) (.post y (.var 0)))
  have u : Proves s (claim q) := by
    apply by_models d j
    exact fun m => k m
  exact exportEq d u x y (fun _ h => h)

def Tests (s : Bundle) (a : Ty) (t u : Term) :=
  ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s → Check o a t u

def Enumerates (s : Bundle) (g : Ty) (p : Inputs) :=
  ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s → Names o g p

theorem lower (n : Enumerates s g p) (k : Tests s a t u) (f h : Term) :
    Related s g a f h ↔ Proves s (.eq (run p f h t) (run p f h u)) := by
  rw [related_iff d j,pointwise_iff d j]
  exact ⟨fun r _ _ _ i => (run_iff i (n i) (k i) ..).mpr (r i),
    fun r _ _ _ i => (run_iff i (n i) (k i) ..).mp (r i)⟩

end Presentation
end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
