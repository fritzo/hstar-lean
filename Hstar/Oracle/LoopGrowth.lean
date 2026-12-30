module

import Hstar.Oracle.AuditPrograms
public import Hstar.Oracle.LoopConversion
import Hstar.Oracle.LoopRead

/-! # Formation from recursive observation and local decoding
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open Hstar.Algebra
open Audit (open_base act compose)
open LocalData (tags term)
open Reflection.Finite (Alphabet Program)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)
variable {a : Alphabet}

open LocalData (Syntax machine)
open Sequent Sequent.Guarded
local notation "T" => term a
local notation "B" => basis (Syntax a)
local notation "D" => Base.guard (stream a) a
local notation "O" => term a (Base.observer (stream a))
local notation "R" => term a (tape a)
local notation "I" => Shallow.Basis.i (basis (Syntax a))
local notation "comp" => Shallow.Basis.dot (basis (Syntax a))
local notation "sub" => Shallow.Basis.sub (basis (Syntax a))
local notation "Q" => Cell (Syntax a)
variable {r : Cell (Syntax a) → Cell (Syntax a) → Prop} {p : Cell (Syntax a)}
variable (e : Reduction a) (c : Logic r)

namespace Reduction
include e

theorem zeroEq : comp O (B).zeroT = comp (B).ci (B).zeroT := by
  have b : O = comp (T (branch a)) (T a.k) := e.beta (observer a)
  have k : comp (T a.k) (B).zeroT = (B).ap (B).k (T Term.k) := LocalData.convert a .seed
  have l : comp (T (branch a)) ((B).ap (B).k (T Term.k)) =
      comp (B).ci (B).zeroT := by
    apply e.beta (x := branch a ◆ (Term.k ▹ Term.k))
      (y := Feedback.boxTerm ◆ (Term.k ▹ a.z))
    apply open_base.ext
    intro x
    have f : v(branch a) ⬝ v(.k) = v(Feedback.boxTerm) ⬝ v(a.z) := first a
    rw [compose,compose,act,Algebra.k_apply,act,Algebra.k_apply,f]
  rw [b,(B).assoc,k,l]

include c

theorem growth : Growth r D where
  seed := by
    change r _ ((Cell.eq O (B).ci).pull (B).zeroT)
    rw [Cell.eq_pull,e.zeroEq]
    exact c.identity _ _
  next := by
    change r _ ((Cell.eq O (B).ci).pull (B).inr)
    rw [Cell.eq_pull]
    have hd : r D (Cell.eq (comp (T a.k) (B).inr) (T Term.inr)) := e.reads c
    have g := c.congruence hd (T (branch a))
    have d : r D (Cell.eq O (B).ci) := c.refl _
    have p := c.congruence d (T (post a))
    have one : O = comp (T (branch a)) (T a.k) := e.beta (observer a)
    have two : comp (T (branch a)) (T Term.inr) = comp (T (post a)) O := e.beta (later a)
    have three : comp (T (post a)) (B).ci = comp (B).ci (B).inr := e.beta (advance a)
    rw [one,(B).assoc]
    rw [two] at g
    rw [three] at p
    exact Machine.chain c g p

end Reduction

end Loop

end Hstar.Observation.Completion.Reflection
