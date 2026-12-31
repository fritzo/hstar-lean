module

public import Hstar.Oracle.TraceNaturality
import Hstar.Oracle.ProgramActions
import Hstar.Oracle.ProgramBeta
import Hstar.Oracle.AuditPrograms
import Hstar.Oracle.ProgramInduction
public import Hstar.Oracle.ObserverBackground
import Hstar.Oracle.ConservativeStages

/-! # Action of the finite machine in arbitrary models of the observer theory -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder.Machines
open Work
open TraceTest (machine)
variable {A : Type} {o : Ops A} {s : Bundle} {b : Bool} {d e r f g x y : A}
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ○ " => product o
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "C" => Term.c
local notation "B" => Term.b
local notation "L" => (Term.c ▹ Term.b)
local notation "Y" => Term.leastFixedPoint
local notation "μ" => o.post Term.leastFixedPoint
local notation "M" => o.post machine
local notation "pre" => o.post (Term.app Term.c Term.b)
local notation "post" => o.post Term.b

open Formal (first second pointwise)

def iterate (v : Ops A) (d f : A) :=
  product v (v.post .s (product v (v.const .pair) f))
    (product v (v.post L (v.post C d)) (v.const B))

variable (m : Interprets o s) (a : core b ⊆ s) (h : Observed o)

include m a in
theorem exchange (f x y : A) : o.post C f •ₐ x •ₐ y = f •ₐ y •ₐ x := by
  obtain ⟨u,l,k⟩ := m.pair f x
  obtain ⟨t,i,j⟩ := m.pair u y
  let p := first ◆ first
  let q := second ◆ first
  have z : Delta.code (pointwise (pointwise (C ◆ p) q) second) =
      Delta.code (pointwise (pointwise p second) q) := by
    apply Delta.red.beta
    apply Audit.open_base.ext
    intro z
    simp only [Audit.shared,Audit.compose,Algebra.c_apply]
  have g := m.convert a z t
  simp only [p,q,m.sub,m.dot,i,j,l,k] at g
  exact g

include m a in
theorem before (f g : A) : pre f •ₐ g = g ○ f := by
  rw [m.post L,m.invoke C,exchange m a,m.point]
  rfl

include m a h in
theorem action (d f : A) : M d •ₐ f = μ (iterate o d f) := by
  rw [machine,m.dot,m.post (B ▹ Y),m.invoke]
  have blue (u v x : A) : post u •ₐ v •ₐ x = u •ₐ (v •ₐ x) := h.compose ..
  rw [blue,m.point,m.dot,m.post (L ▹ _),m.invoke L,before m a]
  simp only [m.dot,m.post (L ▹ B),m.invoke L,before m a]
  rw [h.compose,m.point,before m a,m.dot,m.post (B ▹ Term.pair),m.invoke B]
  rfl

include m a h in
theorem iterate_at (d f r x : A) :
    iterate o d f •ₐ r •ₐ x = o.post .pair (f •ₐ x) •ₐ (r ○ o.post C d •ₐ x) := by
  rw [iterate,h.compose,h.compose,before m a,m.subs a,h.compose,h.compose,
    m.point,m.point]
  rfl

end Hstar.Observation.Completion.Reflection.FirstOrder.Machines
