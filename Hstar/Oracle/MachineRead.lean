module

import Hstar.Oracle.ProgramInduction
import Hstar.Oracle.ProgramBeta
public import Hstar.Oracle.ObserverBackground
public import Hstar.Oracle.TraceNaturality
import Hstar.Oracle.ConservativeStages
import Hstar.Oracle.MachineModel

/-! # One observation recovers the two sides of a simulation square -/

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
local notation "M" => o.post machine
local notation "pre" => o.post (Term.app Term.c Term.b)
local notation "post" => o.post Term.b

open Formal (first second)
local notation "I" => Term.identity

/-- Decode the first successor after an identity output. -/
def peek := (B ▹ (B ▹ first)) ◆ C ◆ (B ▹ second) ◆ (C ▹ I ▹ I)

variable (m : Interprets o s) (a : core b ⊆ s) (h : Observed o)
include m a h

theorem peek_at (t u z : A) : o.post peek t •ₐ u •ₐ z =
    o.post first (o.post second (t •ₐ o.const I •ₐ z) •ₐ u) := by
  have blue (x y z : A) : post x •ₐ y •ₐ z = x •ₐ (y •ₐ z) := h.compose ..
  rw [peek,m.dot,m.dot,m.dot,m.post (C ▹ I ▹ I),m.invoke (C ▹ I),
    m.post (C ▹ I),m.invoke C,exchange m a,
    m.point,m.identity,m.post (B ▹ second),m.invoke B,
    m.post (B ▹ (B ▹ first)),m.invoke B,
    blue,m.invoke B,blue,m.point,exchange m a,blue,m.point]

theorem head (d f z : A) : o.post first (M d •ₐ f •ₐ z) = f •ₐ z := by
  rw [action m a h,h.fixed,iterate_at m a h]
  exact m.couple_first a ..

theorem edge (d f z u : A) :
    o.post first (o.post second (M d •ₐ f •ₐ z) •ₐ u) = f •ₐ (d •ₐ u •ₐ z) := by
  have step : M d •ₐ f = iterate o d f •ₐ (M d •ₐ f) := by
    rw [action m a h]
    exact h.fixed _
  rw [step,iterate_at m a h]
  change o.post first (o.post second (couple o _ _) •ₐ u) = _
  rw [m.couple_second a,h.compose,exchange m a,head m a h]

theorem recover_left (d r : A) : o.post peek (M d ○ pre r) = post r ○ d := by
  apply h.ext
  intro u
  apply h.ext
  intro z
  have blue (x y z : A) : post x •ₐ y •ₐ z = x •ₐ (y •ₐ z) := h.compose ..
  rw [peek_at m a h,h.compose,edge m a h,before m a,h.compose,m.point,m.identity,
    h.compose,blue]

theorem recover_right (e r : A) : o.post peek (pre r ○ M e) = pre r ○ e := by
  apply h.ext
  intro u
  apply h.ext
  intro z
  rw [peek_at m a h,h.compose,before m a,h.compose,edge m a h,m.point,m.identity,
    h.compose,before m a,h.compose]

end Hstar.Observation.Completion.Reflection.FirstOrder.Machines
