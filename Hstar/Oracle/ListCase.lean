module

import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.DataTerms
import Hstar.Oracle.FiniteRange
import Hstar.Oracle.TraceTest

/-! # A Scott list with observable empty and nonempty cases -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "C" => Term.c
local notation "B" => Term.b
local notation "P" => Term.pair
local notation "S" => Term.s
local notation "R" => (Term.k ▹ Term.identity)

theorem vk (x y : Completion) : value K •ₐ x •ₐ y = x := k_apply ..
theorem vi (x : Completion) : value I •ₐ x = x := identity_apply ..
theorem vb (f g x : Completion) : value B •ₐ f •ₐ g •ₐ x = f •ₐ (g •ₐ x) := TraceTest.blue ..
theorem vc (f x y : Completion) : value C •ₐ f •ₐ x •ₐ y = f •ₐ y •ₐ x := tran_apply ..
theorem vr (x y : Completion) : value R •ₐ x •ₐ y = y := by rw [value_app,vk,vi]
theorem vs (f g x : Completion) : value S •ₐ f •ₐ g •ₐ x = f •ₐ x •ₐ (g •ₐ x) := subs_apply ..

def cons := (B ▹ K) ◆ P
def put (a t : Completion) := value cons •ₐ a •ₐ t

def eval (a : Term) := C ▹ I ▹ a
def branch (a : Term) := eval a ◆ eval K
def tag := Term.boolCast ◆ branch (K ▹ (K ▹ R))
def head := branch K
def rest := branch R

theorem put_at (a t z h : Completion) : put a t •ₐ z •ₐ h = h •ₐ a •ₐ t := by
  rw [put,cons,value_comp,value_app,comp_apply,vb,vk]
  exact Horn.pair_at ..

theorem eval_at (a : Term) (t : Completion) : value (eval a) •ₐ t = t •ₐ value a := by
  rw [eval,value_app,value_app,vc,vi]

theorem branch_at (a : Term) (t : Completion) :
    value (branch a) •ₐ t = t •ₐ value K •ₐ value a := by
  rw [branch,value_comp,comp_apply,eval_at,eval_at]

theorem rest_at (a t : Completion) : value rest •ₐ put a t = t := by
  rw [rest,branch_at,put_at,value_app,vk,vi]

theorem head_at (a t : Completion) : value head •ₐ put a t = a := by
  rw [head,branch_at,put_at,vk]

theorem tag_nil : value tag •ₐ value K = value K := by
  rw [tag,value_comp,comp_apply,branch_at,vk]
  exact (bool_fixed_iff _).mpr ⟨_,rfl,Or.inr (Or.inl rfl)⟩

theorem tag_cons (a t : Completion) : value tag •ₐ put a t = value R := by
  rw [tag,value_comp,comp_apply,branch_at,put_at,value_app,value_app K R,vk,vk]
  rw [value_app]
  unfold value
  rw [app_embed]
  exact (bool_fixed_iff _).mpr ⟨_,rfl,Or.inr (Or.inr (Or.inl rfl))⟩

def encode : List Completion → Completion
  | [] => value K
  | a :: l => put a (encode l)

end Hstar.Observation.Completion.ScottData
