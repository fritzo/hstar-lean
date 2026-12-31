module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.UniqueFix
public import Hstar.Oracle.DataTerms
import Hstar.Oracle.TraceTest

/-! # Restricting the actions of a trace observer by another observer -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "C" => Term.c
local notation "B" => Term.b
local notation "P" => Term.pair
local notation "S" => Term.s
local notation "L" => (Term.c ▹ Term.b)
local notation "Y" => Term.leastFixedPoint

namespace Restricted
open TraceTest (blue pre)

def step (r d f : Completion) :=
  let b := value B
  let s := value S
  let p := value P
  let c := value C
  (s •ₐ (b •ₐ p •ₐ f)) ○ ((b •ₐ r) ○ ((c •ₐ b •ₐ (c •ₐ d)) ○ b))

def record (r d f : Completion) := value Y •ₐ step r d f

def key (r d x : Term) :=
  let next := (B ▹ r) ◆ ((L ▹ (C ▹ d)) ◆ B)
  (C ▹ I ▹ x) ◆ Y ◆ (L ▹ next) ◆ S ◆ (B ▹ P)

theorem step_at (r d f t x : Completion) : step r d f •ₐ t •ₐ x =
    pair (f •ₐ x) (r •ₐ (t ○ (value C •ₐ d •ₐ x))) := by
  unfold step value
  rw [comp_apply,subs_apply,blue,comp_apply,blue,comp_apply,pre,comp_apply]
  rfl

theorem action (d t x a : Completion) :
    (t ○ (value C •ₐ d •ₐ x)) •ₐ a = t •ₐ (d •ₐ a •ₐ x) := by
  unfold value
  rw [comp_apply,tran_apply]

theorem unroll (r d f x : Completion) : record r d f •ₐ x =
    pair (f •ₐ x) (r •ₐ (record r d f ○ (value C •ₐ d •ₐ x))) := by
  have k : record r d f = step r d f •ₐ record r d f := UniqueFix.unfold _
  conv => lhs; rw [k,step_at]

theorem run (r d x : Term) (f : Completion) :
    value (key r d x) •ₐ f = record (value r) (value d) f •ₐ value x := by
  simp only [key,value_comp,value_app,comp_apply]
  unfold record step value
  rw [tran_apply,identity_apply,pre]

end Restricted

end Hstar.Observation.Completion.ScottData
