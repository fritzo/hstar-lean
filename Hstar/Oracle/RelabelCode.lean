module

public import Hstar.Oracle.FourProbes
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.MergeSwitch

/-! # Generating any four relabelings from two finite programs -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Relabel
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
open DataTerms (value value_app)

open Reflection
open Formal (first second pointwise)
open Shallow.Basis (hd_pair tl_pair)
open Merge (point_at value_first value_second)
open DataTerms (value_comp)

def branch (a b : Term) :=
  pointwise (pointwise first (a ◆ second)) (b ◆ second)

def mark (b : Term) := Term.pair ▹ b
def push := mark Term.k
def flipBit := mark (Term.k ▹ Term.identity)
def readFour (a b c d : Term) := branch (branch a b) (branch c d)
def drive (a b c d : Term) := branch flipBit (readFour a b c d)

variable {a b c d : Term}

theorem left (a b : Term) (x : Completion) :
    value (branch a b) •ₐ (value push •ₐ x) = value a •ₐ x := by
  rw [push,mark,value_app]
  change value (branch a b) •ₐ (pair K x) = _
  rw [branch,point_at,point_at,value_first,hd_pair,k_apply,value_comp,comp_apply,
    value_second,tl_pair]

theorem right (a b : Term) (x : Completion) :
    value (branch a b) •ₐ (value flipBit •ₐ x) = value b •ₐ x := by
  rw [flipBit,mark,value_app,value_app]
  change value (branch a b) •ₐ (pair (K •ₐ I) x) = _
  rw [branch,point_at,point_at,value_first,hd_pair,k_apply,identity_apply,
    value_comp,comp_apply,value_second,tl_pair]

/-- Any property closed under composition propagates from the two
generators to all four selected programs. -/
theorem generate (Q : Completion → Prop) (join : ∀ x y, Q x → Q y → Q (x ○ y))
    (s : Q (value push)) (t : Q (value (drive a b c d))) :
    Q (value a) ∧ Q (value b) ∧ Q (value c) ∧ Q (value d) := by
  have step {x y : Term} (z : Q (value (branch x y))) : Q (value x) := by
    have j := join _ _ z s
    rwa [show value (branch x y) ○ value push = value x from
      ext_app fun u => by rw [comp_apply,left]] at j
  have k := step t
  have other {x y : Term} (z : Q (value (branch x y))) : Q (value y) := by
    have j := join _ _ z k
    rwa [show value (branch x y) ○ value flipBit = value y from
      ext_app fun u => by rw [comp_apply,right]] at j
  have l := other t
  exact ⟨step (step l),other (step l),step (other l),other (other l)⟩

def dispatch := drive first second (pointwise first second) seed

end Hstar.Observation.Completion.Relabel
