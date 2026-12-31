module

public import Hstar.Oracle.CantorCode
public import Hstar.Oracle.BitStreams
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.LeanVectorValues

/-! # Constructive finite decision trees for arbitrary Lean Boolean vector functions of a fixed size -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k
local notation "S" => Term.s

open StreamOrder (bit bit_at)
open Discovery.Cantor (letter letter_at)

def literal : List Bool → Term
  | [] => K
  | a :: l => cons ▹ letter a ▹ literal l

theorem literal_value (l : List Bool) : value (literal l) = encode (l.map bit) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [literal,value_app,value_app,ih,List.map_cons,encode]
    rw [show value (letter a) = bit a from congrArg embed (letter_at a)]
    rfl

def tree : ℕ → (List Bool → Term) → Term
  | 0, v => K ▹ v []
  | n+1, v =>
    let branch (b : Bool) := tree n (fun l => v (b :: l)) ◆ rest
    S ▹ (S ▹ head ▹ branch true) ▹ branch false

theorem evaluate {n : ℕ} (v : List Bool → Term) (xs : List Bool) (k : xs.length = n) :
    value (tree n v) •ₐ encode (xs.map bit) = value (v xs) := by
  subst n
  induction xs generalizing v with
  | nil => rw [List.length_nil,tree,value_app,vk]
  | cons a xs ih =>
    simp only [List.length_cons,tree,List.map_cons,encode,value_app,vs,head_at,
      value_comp,comp_apply,rest_at,bit_at]
    cases a
    · exact ih _
    exact ih _

def result {n : ℕ} (F : Vector Bool n → Vector Bool n) (l : List Bool) : Term :=
  if h : l.length = n then literal (F ⟨l.toArray,by simpa using h⟩).toList else K

def compile {n : ℕ} (F : Vector Bool n → Vector Bool n) := tree n (result F)

theorem at_vector {n : ℕ} (F : Vector Bool n → Vector Bool n) (x : Vector Bool n) :
    value (compile F) •ₐ name bit x = name bit (F x) := by
  rw [compile,name,evaluate _ _ Vector.length_toList,result,dite_eq_left Vector.length_toList]
  have e : (⟨x.toList.toArray,by simp⟩ : Vector Bool n) = x := Vector.toList_inj.mp (by simp)
  rw [e,literal_value]
  rfl

end Hstar.Observation.Completion.ScottData.LeanVec
