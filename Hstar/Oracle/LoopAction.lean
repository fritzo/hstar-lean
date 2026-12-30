module

import Hstar.Oracle.LoopRead
import Hstar.Oracle.LoopGrowth
public import Hstar.Oracle.LoopConversion
public import Hstar.Oracle.LoopProof
public import Hstar.Oracle.SequentSorts
import Hstar.Oracle.GuardedTranslation
import Hstar.Oracle.LoopInduct
import Hstar.Oracle.LoopRanks
import Hstar.Oracle.LoopReplay

/-! # Set membership as a fixed point of a program action
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
open Reflection.Finite (Alphabet)
open LocalData (Syntax tags term)
open Sequent
open Shallow
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {a : Alphabet}
local notation "U" => Syntax a
local notation "T" => term a
local notation "B" => Sequent.basis (Syntax a)
local notation "D" => Base.guard (stream a) a
local notation "Q" => Cell (Syntax a)
local notation "hd" => Shallow.Basis.hd (Sequent.basis (Syntax a))
local notation "tl" => Shallow.Basis.tl (Sequent.basis (Syntax a))
local notation "I" => Shallow.Basis.i (Sequent.basis (Syntax a))
local notation "comp" => Shallow.Basis.dot (Sequent.basis (Syntax a))
local notation "unit" => trivialQ (Syntax a)

def sorts (a : Alphabet) (op : Term) : Sorts (Syntax a) where
  data := (stream a).guard a
  sets := trivialQ _
  mem := {
    test := fun x y => Cell.eq ((basis (Syntax a)).bin (term a op) x y) y
    action := by
      intro x y t
      rw [Cell.eq_pull,(basis (Syntax a)).bin_dot] }

open Formal (second push)

def atom (op : Term) := push (Finite.bin op Formal.first (Formal.first ◆ second)) (Formal.first ◆ second)

theorem atom_eq (op : Term) :
    ((sorts a op).holds hd) = Cell.mk (layout (Syntax a)).atom (T (atom op)) := rfl

theorem matches_eq (op : Term) (q : Q) :
    (sorts a op).matchesOn q = matchSet (stream a) a (atom op) q := rfl

variable {r : Cell (Syntax a) → Cell (Syntax a) → Prop}
variable (op : Term) (c : Logic r)
include c

theorem cover (w : Collects (stream a) a (atom op) r) (q : Q) :
    Covers r ((sorts a op).names q) := by
  intro p h
  apply w q p
  rw [Sorts.names,Cell.meet_pull,matches_eq] at h
  have t : ((sorts a op).sets.pull hd).pull (repack U) = unit := by
    change ((unit).pull hd).pull (repack U) = _
    rw [unit_pull,unit_pull]
  rw [t] at h
  exact c.trans (c.pair (c.truth _) (c.refl _)) h

theorem initial (e : Reduction a) (w : Invariant (stream a) a r) : (sorts a op).Initial r :=
  e.equation c w ((B).bin (T op) hd (comp I tl)) (comp I tl)

omit c in
theorem compile (e : Reduction a) {Γ : Power.Ctx} {p : Power.Pred Γ} (u : Power.Deriv .full p) :
    Derives (stream a) a (atom op) ((sorts a op).env Γ) ((sorts a op).lang.translate p) := by
  have l : Logic (fun x y : Q => Derives (stream a) a (atom op) x y) :=
    LocalData.rebase_logic (logic (atom op) e.computes e.accepts)
      (T a.z) (T a.s) (T a.fold)
  have w := invariant (atom op) e.computes e.accepts
  exact Guarded.Iteration.sorted (s := sorts a op) l (e.growth l) (e.reads l)
    (initial op l e w) (cover op l (collects (atom op) e.computes e.accepts)) u

end Loop

end Hstar.Observation.Completion.Reflection
