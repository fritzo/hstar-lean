module

public import Hstar.Oracle.WorkFixedSigns
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder

/-! # A dedicated unary predicate and two direct tests on closures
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
namespace Fixed
local notation "bot" => Completion.embed (⊥ : Behavior)
local notation "top" => Completion.embed (Top.top : Behavior)
local notation "id" => Completion.embed (Algebra.denote Term.identity)
local notation "vc" => Completion.embed (Algebra.denote Term.closure)
local notation "yc" => Completion.embed (Algebra.denote Term.leastFixedPoint)
local notation "kc" => Completion.embed (Algebra.denote Term.k)

def native : Port where
  test := .yes .unique
  reject := .no .unique
  pos _ := Iff.rfl
  neg _ := Iff.rfl

theorem closure_unique {f : Completion} (i : app vc f = f) :
    UniqueFix f ↔ top ≤ f := by
  have k : comp f f = f := by
    apply le_antisymm
    · exact le_of_app_le fun x => (comp_apply ..).le.trans (idempotent i x).le
    exact le_of_app_le fun x => (extensive i _).trans_eq (comp_apply ..).symm
  rw [constant_iff k]
  constructor
  · exact fun h => top_of_bot ((extensive i _).trans h)
  intro h
  exact (le_embed_top _).trans ((top_apply _).ge.trans (app_mono h le_rfl))

def closures : Bundle :=
  [one fun f => ⟨[closed f,native.test f],.eq f TOP⟩,
   one fun f => ⟨[closed f,.nle TOP f],native.reject f⟩,
   one fun f => ⟨[.eq (f ◆ f) f,.nle (f ▹ TOP) (f ▹ BOT)],native.reject f⟩]

theorem closures_ok : Certified closures := by
  refine certified_cons ?_ (certified_cons ?_ (certified_cons ?_ nil))
  · intro σ h
    change v(σ 0) = v(TOP)
    rw [Merge.value_top]
    exact le_antisymm (le_embed_top _) ((closure_unique h.1).mp h.2)
  · intro σ h
    have t : ¬ v(TOP) ≤ v(σ 0) := h.2
    rw [Merge.value_top] at t
    exact fun u => t ((closure_unique h.1).mp u)
  intro σ h
  have e : v(σ 0 ◆ σ 0) = v(σ 0) := h.1
  have j : ¬ v(σ 0 ▹ TOP) ≤ v(σ 0 ▹ BOT) := h.2
  rw [value_comp] at e
  rw [value_app,value_app,Merge.value_top,DataTerms.value_bot] at j
  exact fun u => j ((constant_iff e).mp u)

def positive := native.introRules ++ native.elimination
def signed := native.comparison ++ native.viaClosure ++ closures

theorem positive_ok : Certified positive := native.intro_ok.append native.elimination_ok
theorem signed_ok : Certified signed := (native.comparison_ok.append native.via_ok).append closures_ok

end Fixed

end Hstar.Observation.Completion.Reflection.Work
