module

public import Hstar.Oracle.ApartTypes
public import Hstar.Oracle.FiniteConversion
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.MergeSwitch

/-! # Carrying a parameter without changing any simple type judgment

At the observation, pair both possible results with the same parameter.
Under an arrow, carry it on the output. Reading the parameter requires
no assumptions. On the image even the entire original program is recoverable.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Dependent
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "SEMI" => embed Behavior.rawSemi
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => comp
open Reflection
open Cut.OpenModel (hd tl push hd_pair tl_pair push_at)
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "PAIR" => embed (Algebra.denote Term.pair)
open DataTerms (value value_app value_comp value_bot curry)
open Reflection.Formal (first second pointwise)
open Reflection.Merge (value_first value_second point_at curry_at)
open Shallow.Basis (concrete)
local infixl:80 " ▹ " => Term.app
local infixr:70 " ◇ " => Term.comp
namespace Simple
local infixr:50 " ⇛ " => Simple.arr
local notation "hd₀" => concrete.hd
local notation "tl₀" => concrete.tl

def constant : Simple → Term
  | .apart => .identity
  | .arr _ b => Term.k ◇ b.constant

theorem constant_iff (a : Simple) (x : Completion) :
    a.Has (value a.constant ⋅ x) ↔ Apart x := by
  induction a generalizing x with
  | apart => rw [constant,show value .identity = I from rfl,identity_apply]; rfl
  | arr a b ha hb =>
    rw [constant,value_comp,comp_apply,Has]
    change (∀ y, a.Has y → b.Has (K ⋅ _ ⋅ y)) ↔ _
    obtain ⟨y,i,_⟩ := onto BOT
    simp only [k_apply,hb]
    exact ⟨fun h => h _ ((ha y).mpr i),fun h _ _ => h⟩

theorem inhabited (a : Simple) : ∃ x, a.Has x := by
  obtain ⟨x,i,_⟩ := onto BOT
  exact ⟨_,(a.constant_iff x).mpr i⟩

/-- Apply the first field to one argument, retaining the second field. -/
def thread := Formal.push (pointwise (first ◇ first) second) (second ◇ first)

theorem thread_at (x t z : Completion) :
    value thread ⋅ pair (pair x t) z = pair (x ⋅ z) t := by
  simp only [thread,Merge.pair_at,point_at,value_first,value_second,value_comp,comp_apply,
    Shallow.Basis.hd_pair,Shallow.Basis.tl_pair]

def carry : Simple → Term
  | .apart => curry ▹ thread
  | .arr _ b => curry ▹ (b.carry ◇ thread)

def get : Simple → Term
  | .apart => second ◇ (Term.c ▹ Term.identity ▹ Term.bottom)
  | .arr _ b => b.get ◇ (Term.c ▹ Term.identity ▹ Term.bottom)

def strip : Simple → Term
  | .apart => Term.b ▹ first
  | .arr _ b => Term.b ▹ b.strip

theorem carry_at (a b : Simple) (x t z : Completion) :
    value (a ⇛ b).carry ⋅ pair x t ⋅ z = value b.carry ⋅ pair (x ⋅ z) t := by
  rw [carry,curry_at,value_comp,comp_apply,thread_at]

theorem carry_base (x t z : Completion) :
    value apart.carry ⋅ pair x t ⋅ z = pair (x ⋅ z) t := by
  rw [carry,curry_at,thread_at]

theorem carry_iff (a : Simple) (x t : Completion) :
    a.Has (value a.carry ⋅ pair x t) ↔ a.Has x := by
  induction a generalizing x with
  | apart =>
    simp only [Has,Apart,hd,tl,tran_apply,identity_apply,carry_base,ne_eq,Cut.OpenModel.pair_eq,and_true]
  | arr a b _ ih =>
    rw [Has,Has]
    exact forall_congr' fun z => forall_congr' fun _ => by rw [carry_at,ih]

private theorem at_bot (x : Completion) :
    value (Term.c ▹ Term.identity ▹ Term.bottom) ⋅ x = x ⋅ BOT := by
  rw [value_app,value_app,value_bot]
  exact (tran_apply I BOT x).trans (by rw [identity_apply])

theorem get_carry (a : Simple) (x t : Completion) :
    value a.get ⋅ (value a.carry ⋅ pair x t) = t := by
  induction a generalizing x with
  | apart => rw [get,value_comp,comp_apply,at_bot,carry_base,value_second,Shallow.Basis.tl_pair]
  | arr a b _ ih => rw [get,value_comp,comp_apply,at_bot,carry_at,ih]

theorem strip_carry (a : Simple) (x t : Completion) :
    value a.strip ⋅ (value a.carry ⋅ pair x t) = x := by
  induction a generalizing x with
  | apart =>
    apply ext_app
    intro z
    rw [strip,value_app]
    change (value first ◆ _) ⋅ z = _
    rw [comp_apply,carry_base,value_first,Shallow.Basis.hd_pair]
  | arr a b _ ih =>
    apply ext_app
    intro z
    rw [strip,value_app]
    change (value b.strip ◆ _) ⋅ z = _
    rw [comp_apply,carry_at,ih]

end Simple
end Dependent
end Hstar.Observation.Completion
