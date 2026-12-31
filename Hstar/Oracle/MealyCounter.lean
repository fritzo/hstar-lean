module

public import Hstar.Oracle.MealyFinite
import Hstar.Oracle.MealyCanonical

/-! # A finite program requiring infinitely many distinct online states -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec.Mealy
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "S" => Term.s

open StreamOrder (bit)

def counter : Machine ℕ where
  step i b := if b then i+1 else i-1
  out i _ := i == 0

def pop := S ▹ (S ▹ tag ▹ (K ▹ K)) ▹ rest

theorem pop_at (i : ℕ) : value pop •ₐ size i = size (i-1) := by
  rw [pop,value_app,value_app,value_app,value_app,value_app,vs,vs,vk]
  cases i with
  | zero => rw [size_zero,tag_nil,vk]
  | succ i => rw [size_succ,tag_cons,vr,rest_at,Nat.succ_sub_one]

def implementCounter : Implementation counter where
  code := numeral
  next b := if b then cons ▹ I else pop
  emit _ := tag
  move i b := by
    rw [numeral_at,numeral_at]
    cases b
    · exact pop_at i
    rw [ite_eq_left rfl,value_app]
    exact (size_succ i).symm
  read i _ := by
    rw [numeral_at]
    cases i with
    | zero => rw [size_zero,tag_nil]; rfl
    | succ i => rw [size_succ,tag_cons]; rfl

theorem counter_injective : Function.Injective counter.run := by
  intro i
  induction i with
  | zero =>
    intro j h
    cases j with
    | zero => rfl
    | succ j =>
      have z : [true] = [false] := congrFun h [false]
      cases z
  | succ i ih =>
    intro j h
    cases j with
    | zero =>
      have z : [false] = [true] := congrFun h [false]
      cases z
    | succ j =>
      apply congrArg Nat.succ
      apply ih
      have e := congrArg (fun f => residual f [false]) h
      change residual _ _ = residual _ _ at e
      rw [Machine.remaining,Machine.remaining] at e
      exact e

theorem counter_state (n : ℕ) : counter.run n ∈ States (counter.run 0) := by
  have k (i) : counter.after i (List.replicate n true) = i+n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,Machine.after,ih]
      change i+1+n = _
      omega
  exact ⟨List.replicate n true, by rw [Machine.remaining,k,Nat.zero_add]⟩

theorem infinite_counter : (States (counter.run 0)).Infinite := by
  apply (Set.infinite_range_of_injective counter_injective).mono
  rintro _ ⟨n,rfl⟩
  exact counter_state n

theorem beyond_finite :
    (∃ t : Term, Runs bit bit (value t) (asArrow _ (counter.causal 0))) ∧
    ¬ ∃ (σ : Type) (_ : Finite σ) (m : Machine σ) (q : σ), m.run q = counter.run 0 :=
  ⟨⟨_,implementCounter.correct 0⟩,fun h => infinite_counter (characterization.mp h).2⟩

end Hstar.Observation.Completion.ScottData.LeanVec.Mealy
