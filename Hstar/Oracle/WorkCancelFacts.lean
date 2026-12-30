module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ComplementMask
public import Hstar.Oracle.WorkSpelling
public import Hstar.Oracle.WorkSquare
import Hstar.Oracle.WorkComponent

/-! # A positive cancellation fact and one closed test of nonzero input
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
open Flat
open Flat.Exchange (meaning)
open DataTerms (value value_app value_comp)
open Shallow.Basis (concrete)
open Formal (push first second)
open Flat.Spell (atom deny neg)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "Y" => Term.leastFixedPoint
local notation "T" => Spell.top
local notation "v(" x ")" => value x
local notation "V" => Term.closure
local notation "D" => Term.div
namespace Cancel
open Formal (pointwise)
local notation "Z" => K ▹ BOT
local notation "A" => K ▹ TOP
local notation "X" => first ◆ second
local notation "H" => second ◆ second
local notation "bottom" => Completion.embed (⊥ : Behavior)
local notation "top" => Completion.embed (Top.top : Behavior)
open Square (test)
open Shallow.Basis (bin_at)
open Flat.Double (sub_at)
open Reflection.Finite (bin value_point value_bin)

def look (x : Term) := bin .b first (.box ◆ x)
def matchQ := atom (look X) (look H)
def lowQ := atom (pointwise first Z) Z
def highQ := atom (D ◆ pointwise first A) A
def cancel := seq (push (push matchQ lowQ) highQ) (atom X H)
def splitQ := seq (neg (atom I Z)) (atom D A)
def supplement : Bundle := [ground ⟨[],cancel⟩,ground ⟨[],splitQ⟩]

theorem cancel_agrees : Square.accepts cancel ↔ cancel.True :=
  Square.agree_seq (((Square.test _ _).push (Square.test _ _)).push (Square.test _ _)) (Square.test _ _)

theorem split_true : splitQ.True := by
  rw [splitQ,seq_iff,neg_value,atom_value,atom_value]
  refine ⟨(Form.atom _ _).neg,Form.atom _ _,fun e h => ?_⟩
  simp only [holds_neg (Form.atom _ _),holds_atom,value_app,
    show v(K) = Completion.embed (Algebra.denote Term.k) from rfl,k_apply,
    show v(I) = Completion.embed (Algebra.denote Term.identity) from rfl,
    identity_apply,DataTerms.value_bot,Merge.value_top] at h ⊢
  exact (Complement.div_top _).mpr h

theorem cancel_true : cancel.True := by
  rw [cancel,seq_iff,Finite.value_push,Finite.value_push,matchQ,lowQ,highQ,
    atom_value,atom_value,atom_value,atom_value]
  refine ⟨((Form.atom _ _).push (Form.atom _ _)).push (Form.atom _ _),Form.atom _ _,
    fun e h => ?_⟩
  simp only [holds_push,holds_atom,look,value_bin,bin_at,value_point,sub_at,
    value_comp,comp_apply,value_app,show v(K) = Completion.embed (Algebra.denote Term.k) from rfl,
    k_apply,DataTerms.value_bot,Merge.value_top] at h
  rw [holds_atom]
  by_contra n
  apply (Complement.div_top _).mp h.2
  refine (Polar.collapse ?_ n).trans h.1.2
  intro f
  have j := congrArg (fun z => app z f) h.1.1
  rw [show v(Term.box) = Generation.box by rw [Term.box,value_app]; rfl] at j
  change app (Completion.comp (app v(first) e) (app Generation.box (app v(first) (app v(second) e)))) f =
    app (Completion.comp (app v(first) e) (app Generation.box (app v(second) (app v(second) e)))) f at j
  simp only [value_comp,comp_apply]
  rwa [comp_apply,comp_apply,Generation.box_at,Generation.box_at] at j

theorem supplement_ok : Certified supplement :=
  certified_cons (fun _ _ => cancel_true) (certified_cons (fun _ _ => split_true) nil)

end Cancel

end Hstar.Observation.Completion.Reflection.Work
