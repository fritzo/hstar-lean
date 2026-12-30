module

import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.FiniteConversion
import Hstar.Oracle.MergeSwitch

/-! # Moving a ranked value up one level
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Merge
open Shallow.Basis (concrete push_at hd_pair tl_pair)
open DataTerms
open Formal (first second pointwise push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)

def promoteBase :=
  let u := push (first ◆ first) (second ◆ first)
  let v := push (second ◆ first) (first ◆ first)
  curry ▹ push (push (pointwise second u) (pointwise second v))
    (Term.k ▹ (Term.pair ▹ Term.top ▹ Term.bottom))

theorem promoteBase_at (x : Completion) :
    Holds 1 (app (value promoteBase) x) ↔ Holds 0 x := by
  let u := pair (app hd x) (app tl x)
  let v := pair (app tl x) (app hd x)
  have e (p : Completion) : Holds 0 (app (app (value promoteBase) x) p) ↔
      app p u = TOP ∧ app p v = BOT := by
    rw [promoteBase,curry_at,Holds]
    simp only [pair_at,point_at,value_comp,comp_apply,value_first,value_second,
      hd_pair,tl_pair,value_app,value_top,value_bot,u,v]
    change pair _ _ = app (app (value .k) (pair TOP BOT)) (pair x p) ↔ _
    rw [show value .k = embed (Algebra.denote Term.k) from rfl,k_apply,Cut.OpenModel.pair_eq]
  rw [holds_step,← not_exists]
  simp only [e]
  rw [separated_iff,not_not,Shallow.pair_le_iff,Holds,le_antisymm_iff]

def promoteOne : ℕ → Term
  | 0 => promoteBase
  | n + 1 => Term.b ▹ promoteOne n

theorem promoteOne_at (n : ℕ) (x : Completion) :
    Holds (n+1) (app (value (promoteOne n)) x) ↔ Holds n x := by
  induction n generalizing x with
  | zero => exact promoteBase_at _
  | succ n ih =>
    rw [promoteOne,value_app]
    change Holds _ (comp (value (promoteOne n)) x) ↔ _
    rw [holds_step,holds_step n x]
    exact forall_congr' fun y => by rw [comp_apply,ih]

def pad : ℕ → ℕ → Term
  | 0, _ => Term.identity
  | k+1, n => promoteOne (n+k) ◆ pad k n

theorem pad_at (k n : ℕ) (x : Completion) :
    Holds (n+k) (app (value (pad k n)) x) ↔ Holds n x := by
  induction k with
  | zero =>
    change Holds n (app I x) ↔ _
    rw [identity_apply]
  | succ k ih =>
    rw [pad,value_comp,comp_apply,Nat.add_succ,promoteOne_at,ih]

end Hstar.Observation.Completion.Reflection.Merge
