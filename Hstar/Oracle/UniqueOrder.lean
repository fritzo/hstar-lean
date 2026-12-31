module

public import Hstar.Oracle.FixedType
public import Hstar.Oracle.ObserverBackground
public import Hstar.Oracle.StageInduction
import Hstar.Oracle.ObserverClosure
import Hstar.Oracle.ProgramInduction

/-! # Fixed point subtypes in ordered program models -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {o : Ops A} {s : Bundle} {b : Bool}
open Work.Signed
local notation "Y" => Term.leastFixedPoint
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "V" => Term.closure
local notation "D" => Term.div
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local notation "δ" => o.post D
local notation "cl" => o.post V
local notation "μ" => o.post Y
local notation "lo" => o.const BOT
local notation "hi" => o.const TOP

def UniquePoint (o : Ops A) (f : A) := ∀ x, o.ap f x = x → x = o.post Y f

theorem Interprets.single (m : Interprets o s) (f : Term) :
    FixedType.Single o f ↔ UniquePoint o (o.const f) := by
  simp only [FixedType.Single,UniquePoint,m.post,m.ap]

namespace UniquePoint
variable {f g x y : A} (u : UniquePoint o f) (h : Observed o) (i : Indexed.Induction o)
include h

theorem of_le (a : ∀ x, f •ₐ x = x → Below o x (μ f)) (ind : Indexed.Induction o) :
    UniquePoint o f := fun x e => h.antisymm (a x e)
      (h.least ind (by rw [e]; exact h.idem _))

theorem rotate (w : UniquePoint o (f ∘ₐ g)) : UniquePoint o (g ∘ₐ f) := by
  have k (z : A) (e : (g ∘ₐ f) •ₐ z = z) : z = g •ₐ μ (f ∘ₐ g) := by
    rw [h.compose] at e
    have t := w (f •ₐ z) (by rw [h.compose,e])
    rw [← t,e]
  exact fun z e => (k z e).trans (k _ (h.fixed _).symm).symm

theorem root (w : UniquePoint o (f ∘ₐ f)) : UniquePoint o f := by
  have k (z : A) (e : f •ₐ z = z) : z = μ (f ∘ₐ f) := w z (by rw [h.compose,e,e])
  exact fun z e => (k z e).trans (k _ (h.fixed _).symm).symm

include u

theorem upper (p : Below o x (f •ₐ x)) : Below o x (μ f) := by
  have a := h.inflation f x
  have e : f •ₐ (cl f •ₐ x) = cl f •ₐ x := by
    apply h.antisymm (h.invariant ..)
    have t := h.trans p (h.argument f a)
    have r : cl f •ₐ x = f •ₐ (cl f •ₐ x) := (h.unfold f x).trans t
    rw [← r]
    exact h.idem _
  exact (u _ e) ▸ a

theorem commute (e : g ∘ₐ f = f ∘ₐ g) : g •ₐ μ f = μ f :=
  u _ (by rw [← h.compose,e.symm,h.compose,← h.fixed])

theorem coincide (v : UniquePoint o g) (e : g ∘ₐ f = f ∘ₐ g) : μ f = μ g :=
  v _ (u.commute h e)

include i

theorem compare (p : Below o x (f •ₐ x)) (q : Below o (f •ₐ y) y) : Below o x y :=
  h.trans (u.upper h p) (h.least i q)

theorem shrink (a : Below o g f) (k : Below o (μ f) (μ g)) : UniquePoint o g := by
  apply of_le h _ i
  intro z e
  have t := h.ap a z
  rw [e] at t
  exact h.trans (u.upper h t) k

theorem compose (e : g ∘ₐ f = f ∘ₐ g) : UniquePoint o (f ∘ₐ g) := by
  apply of_le h _ i
  intro z a
  rw [h.compose] at a
  have p : Below o (cl g •ₐ z) (f •ₐ (cl g •ₐ z)) := by
    apply h.leastClosure i
    · have r := h.argument f (h.first g z)
      rwa [a] at r
    rw [← h.compose,e,h.compose]
    exact h.argument _ (h.invariant ..)
  apply h.trans (h.trans (h.inflation ..) (u.upper h p))
  apply h.least i
  have l : Below o (μ (f ∘ₐ g)) (g •ₐ μ (f ∘ₐ g)) := by
    apply h.least i
    rw [h.compose,← h.compose f,e.symm,h.compose,e,← h.compose f,← h.fixed]
    exact h.idem _
  have k := h.argument f l
  rwa [← h.compose f,← h.fixed] at k

end UniquePoint
end Hstar.Observation.Completion.Reflection.FirstOrder
