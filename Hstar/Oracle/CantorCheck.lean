module

public import Hstar.Oracle.CantorPower
import Hstar.Oracle.MergeSwitch
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.PowerWitness

/-! # One fixed equation with a finite witness for success on every binary stream -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery.Cantor
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "C" => Term.c
local notation "B" => Term.b
local notation "P" => Term.pair
local notation "S" => Term.s

open ScottData (done vi vk vs vc vb cons size power with_depth)
open Reflection.Formal (push)
open Reflection.Merge (pair_at)
open Cut.OpenModel (pair_eq)

def judge := (S ▹ (P ◆ done)) ◆ (C ▹ tower) ◆ (B ▹ Term.div)
def expect := push (K ▹ I) (C ▹ tower ▹ goal)

theorem judge_at (f x : Completion) :
    value judge •ₐ f •ₐ x = value expect •ₐ x ↔
      value done •ₐ x = value I ∧ value tower •ₐ x •ₐ (value Term.div ○ f) =
        value tower •ₐ x •ₐ value goal := by
  have e : value B •ₐ value Term.div •ₐ f = value Term.div ○ f := rfl
  simp only [judge,expect,value_comp,value_app,comp_apply,vs,vc,vk,pair_at,e]
  exact pair_eq

def witness : ℕ → Term
  | 0 => K
  | n+1 => cons ▹ I ▹ witness n

theorem numeral (n : ℕ) : value (witness n) = size n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [witness,value_app,value_app,ih,ScottData.size_succ]
    rfl

theorem valid_depth (f : Completion) (n : ℕ) :
    value judge •ₐ f •ₐ value (witness n) = value expect •ₐ value (witness n) ↔ enough f n := by
  rw [numeral,judge_at,compare]
  exact and_iff_right (ScottData.good _).1

theorem certified (f : Completion) :
    live f ↔ ∃ x, value judge •ₐ f •ₐ x = value expect •ₐ x := by
  simp only [judge_at,tower]
  rw [with_depth _ _ _ (fun w => w •ₐ (value Term.div ○ f) = w •ₐ value goal)]
  exact (finite_depth f).trans (exists_congr fun n => (compare f n).symm)

theorem finite (f : Completion) :
    live f ↔ ∃ n, value judge •ₐ f •ₐ value (witness n) = value expect •ₐ value (witness n) := by
  simp only [valid_depth]
  exact finite_depth f

end Hstar.Observation.Completion.Discovery.Cantor
