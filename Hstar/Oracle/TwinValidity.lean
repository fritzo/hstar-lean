module

import Hstar.Oracle.FlatRelated
public import Hstar.Oracle.FixRespectFlat
public import Hstar.Oracle.LocalMeaning
public import Hstar.Oracle.TwinSequents
import Hstar.Oracle.FlatValidity
import Hstar.Oracle.TwinFixed

/-! # The ordinary rules and induction in a product model
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
namespace Twin
open Sequent Shallow
open Flat (Rules failure evaluate_all evaluate_push evaluate_atom evaluate_negative eval_hd
  eval_tl eval_failure eval_test eval_ap)
open LocalData (Syntax term tags)
open Reflection.Finite (Alphabet)
variable {a : Alphabet}
local notation "U" => Syntax a
local notation "T" => term a
local notation "B" => Sequent.basis (Syntax a)
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "Y" => T Term.leastFixedPoint
open LocalData (evaluate evaluateDot evaluateBin tags_valid)
open Shallow.Basis (concrete hd_pair tl_pair bin_at)
variable (h : a.OrbitValid)
local notation "ev" => evaluate h

def valid (p q : U) := Seq (ev p) (ev q)

theorem valid_fresh (p q : U) :
    valid h p ((B).all q) ↔ valid h ((B).push (comp p tl) (comp q (repack U))) (failure U) := by
  rw [valid,valid,evaluate_all,evaluate_push,repack,evaluateDot,evaluateDot,
    evaluate_push,eval_tl,eval_hd,eval_failure]
  exact Seq.fresh _ _

theorem sound_rules : Rules (valid h) where
  test p q := by rw [valid,evaluate_atom]; exact Seq.atom _ _
  trans i j := Seq.trans i j
  pull i t := by rw [valid,evaluateDot,evaluateDot]; exact Seq.pull i _
  left i j := by rw [valid,evaluate_push]; exact Seq.left i j
  right i j := by rw [valid,evaluate_push]; exact Seq.right i j
  meet i j := by rw [valid,evaluate_push]; exact Seq.pair i j
  freshOn _ _ := valid_fresh h _ _
  fresh := valid_fresh h
  form i := by rw [valid,evaluate_all]; exact Seq.reject i
  stable i := by
    rw [valid,evaluate_negative,evaluate_negative]
    exact Seq.dne i
  identity i t := by rw [valid,evaluate_atom]; exact Seq.identity i _
  replace i := by
    simp only [valid,keep,Sequent.fst,Sequent.snd,evaluate_push,evaluate_atom,
      evaluateDot,eval_hd,eval_tl]
    exact Seq.replace i


theorem sound_fixed : FixRespect.Plain B (valid h) Y := by
  intro p u v f i
  rw [valid,evaluateDot,eval_test] at i
  rw [valid,evaluate_atom,evaluateDot,evaluateDot,eval_ap]
  exact plain_valid _ _ _ _ i


end Twin

end Hstar.Observation.Completion.Reflection
