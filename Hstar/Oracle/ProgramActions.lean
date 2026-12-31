module

public import Hstar.Oracle.ProgramInterpretation
import Hstar.Oracle.AuditPrograms
import Hstar.Oracle.ProgramBeta

/-! # Basic actions on arbitrary elements of a syntactic model -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}

namespace Interprets
open Delta (Plain code red)
open Audit (open_base act compose shared)
local notation "I" => Term.identity
local notation "E" => (Term.c ▹ I)
variable (m : Interprets o s) (d : core b ⊆ s)
include m d

theorem eval_at (x y : A) : o.ap (o.post E x) y = o.ap y x := by
  obtain ⟨t,i,j⟩ := m.pair y x
  have e : code (pointwise (E ◆ second) first) = code (pointwise first second) := by
    apply red.beta
    apply open_base.ext
    intro z
    simp only [shared,compose,act,Algebra.c_apply,Algebra.identity_apply]
  have a := m.convert d e t
  rwa [m.sub,m.dot,m.sub,i,j] at a

theorem konst (x y : A) : o.ap (o.post .k x) y = x := by
  obtain ⟨t,i,j⟩ := m.pair y x
  have e : code (pointwise (Term.k ◆ second) first) = code second := by
    apply red.beta
    apply open_base.ext
    intro z
    simp only [shared,compose,Algebra.k_apply]
  have a := m.convert d e t
  rwa [m.sub,m.dot,i,j] at a

theorem subs (x y z : A) : o.ap (o.ap (o.post .s x) y) z =
    o.ap (o.ap x z) (o.ap y z) := by
  obtain ⟨u,l,k⟩ := m.pair x y
  obtain ⟨t,i,j⟩ := m.pair u z
  let a := first ◆ first
  let c := second ◆ first
  have e : code (pointwise (pointwise (Term.s ◆ a) c) second) =
      code (pointwise (pointwise a second) (pointwise c second)) := by
    apply red.beta
    apply open_base.ext
    intro v
    simp only [shared,compose,Algebra.s_apply]
  have h := m.convert d e t
  simp only [a,c,m.sub,m.dot,i,j,l,k] at h
  exact h

end Interprets
end Hstar.Observation.Completion.Reflection.FirstOrder
