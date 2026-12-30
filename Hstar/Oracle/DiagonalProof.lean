module

public import Hstar.Oracle.DiagonalCode
import Hstar.Oracle.AuditPrograms

/-! # Proving the three diagonal equations without invoking comprehension
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Delta
open Hstar.Algebra Sequent Loop.Callback
open Formal (pointwise first second)
open Audit (open_base compose act shared binary)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)
local notation "B" => Sequent.basis Plain
local notation "comp" => Shallow.Basis.dot B
local notation "seed" => Shallow.Basis.zeroT B
local notation "next" => Shallow.Basis.inr B
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "I" => Shallow.Basis.i B
local notation "K" => Shallow.Basis.k B
local notation "ap" => Shallow.Basis.ap B
local notation "sub" => Shallow.Basis.sub B
local notation "bin" => Shallow.Basis.bin B
local notation "diagT" => pointwise same Term.identity
local notation "identT" => Term.k ▹ Term.identity
local notation "seedT" => Term.k ▹ Term.k
local notation "BOT" => Term.k ▹ Term.bottom
local notation "N" => Term.inr

def observe (p x : Plain) := bin (code Term.b) (view p) (comp (B).ci x)

theorem strict_eq : view (U := Plain) (code strict) = sub (view (U := Plain) (code same)) (ap K (B).bot) := by
  apply red.beta (x := atPair strict) (y := pointwise (atPair same) BOT)
  apply open_base.ext
  intro x
  simp only [atPair,shared,compose,act,Algebra.k_apply,strict_at]

theorem blank_eq : view (U := Plain) (code blank) = ap K (B).bot := by
  apply red.beta (x := atPair blank) (y := BOT)
  apply open_base.ext
  intro x
  simp only [atPair,shared,compose,act,Algebra.k_apply,blank_at]

theorem lhs_eq : view (U := Plain) (code lhs) = observe (code same) tl := by
  apply red.beta (x := atPair lhs)
    (y := Finite.bin Term.b (atPair same) (Term.box ◆ second))
  apply open_base.ext
  intro x
  simp only [atPair,shared,compose,binary,lhs,act,diag_at,Algebra.identity_apply]

theorem rhs_eq : view (U := Plain) (code rhs) = observe (code same) hd := by
  apply red.beta (x := atPair rhs)
    (y := Finite.bin Term.b (atPair same) (Term.box ◆ first))
  apply open_base.ext
  intro x
  simp only [atPair,shared,compose,binary,rhs,act,other_at,Algebra.identity_apply]

theorem seed_eq : comp (sub (code same) I) seed = comp (ap K I) seed := by
  apply red.beta (x := diagT ◆ seedT) (y := identT ◆ seedT)
  apply open_base.ext
  intro x
  simp only [compose,shared,act,Algebra.k_apply,Algebra.identity_apply,same_zz]

theorem next_eq : comp (sub (code same) I) next = sub (code same) I := by
  apply red.beta (x := diagT ◆ N) (y := diagT)
  apply open_base.ext
  intro x
  simp only [compose,shared,Algebra.identity_apply,same_ss]

local notation "reader" => Flat.callback red
local notation "D" => Cell.eq (Loop.Callback.observer reader) (Shallow.Basis.ci B)
variable {r : Cell Plain → Cell Plain → Prop}
  (c : Logic r) (w : Loop.Compares r (Flat.callback red).tape)
include c w

theorem diagonal : r D (Cell.eq (sub (code same) I) (ap K I)) := by
  apply (reader).single c w
  · rw [seed_eq]
    exact c.identity _ _
  rw [next_eq,(B).constant]
  exact c.right _ _

local notation "two" => Cell.meet (Cell.pull D tl) (Cell.pull D hd)

theorem strictness :
    r two (Cell.eq (sub (view (U := Plain) (code same)) (ap K (B).bot)) (ap K (B).bot)) := by
  have h := compare c w edgesStrict stepStrict stepBlank
  rwa [strict_eq,blank_eq] at h

theorem leibniz :
    r two (Cell.eq (observe (code same) tl) (observe (code same) hd)) := by
  have h := compare c w edgesBox stepLeft stepRight
  rwa [lhs_eq,rhs_eq] at h

end Delta

end Hstar.Observation.Completion.Reflection
