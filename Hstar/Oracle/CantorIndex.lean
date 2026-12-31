module

public import Hstar.Oracle.ListCase
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.CantorStep

/-! # Reading a single bit forgets every preceding branch even on malformed tails -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Discovery.Cantor
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local notation "K" => Term.k

open PartrecCompiler (num num_succ_apply)
open ScottData (eval eval_at vi vk vc)

def index : ℕ → Term
  | 0 => K
  | n+1 => K ▹ eval (index n)

theorem index_at (n : ℕ) : value (index n) = embed (num n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [index,value_app,eval,value_app,ih,value_app]
    apply le_antisymm <;> apply le_of_app_le <;> intro x <;> apply le_of_app_le <;> intro y
    · rw [vk,vc,vi]
      approximate_completion
      exact (num_succ_apply ..).ge
    rw [vk,vc,vi]
    approximate_completion
    exact (num_succ_apply ..).le

def atBit (n : ℕ) := value (eval (index n))

theorem atBit_apply (n : ℕ) (x : Completion) : atBit n •ₐ x = x •ₐ embed (num n) := by
  rw [atBit,eval_at,index_at]

theorem after (n : ℕ) (b : Bool) (x : Completion) :
    rest (atBit n) b •ₐ x = value (index n) •ₐ value (letter b) •ₐ x := by
  rw [rest,comp_apply,atBit,eval_at,advance,value_app]
  exact Horn.pair_at ..

def constant (b : Bool) := value (K ▹ letter b)

theorem immediately (b : Bool) : rest (atBit 0) b = constant b := by
  have e (x) : rest (atBit 0) b •ₐ x = constant b •ₐ x := by
    rw [after,constant,index,value_app,vk]
  exact le_antisymm (le_of_app_le fun x => (e x).le) (le_of_app_le fun x => (e x).ge)

theorem forget (n : ℕ) (b : Bool) : rest (atBit (n+1)) b = atBit n := by
  have e (x) : rest (atBit (n+1)) b •ₐ x = atBit n •ₐ x := by
    rw [after,index,value_app,vk]
    rfl
  exact le_antisymm (le_of_app_le fun x => (e x).le) (le_of_app_le fun x => (e x).ge)

end Hstar.Observation.Completion.Discovery.Cantor
