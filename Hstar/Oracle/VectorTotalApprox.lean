module

public import Hstar.Oracle.VectorApproximation
import Hstar.Oracle.CompletedOrder

/-! # Finite total extensions of any bounded fragment of a Boolean vector operation -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "S" => Term.s
local notation "BOT" => embed (⊥ : Behavior)

open StreamOrder (bit)

def beyond : ℕ → Term
  | 0 => K ▹ I
  | n+1 => S ▹ (eval Term.bottom ◆ tag) ▹ (beyond n ◆ rest)

theorem above (n i : ℕ) :
    value (beyond n) •ₐ size i = if n ≤ i then value I else BOT := by
  induction n generalizing i with
  | zero => rw [beyond,value_app,vk,ite_eq_left (Nat.zero_le _)]
  | succ n ih =>
    rw [beyond,value_app,value_app,vs,value_comp,comp_apply,eval_at,value_comp,comp_apply,
      DataTerms.value_bot]
    cases i with
    | zero => rw [size_zero,tag_nil,vk,ite_eq_right (Nat.not_succ_le_zero _)]
    | succ i =>
      rw [size_succ,tag_cons,vr,rest_at,ih]
      simp only [Nat.succ_le_succ_iff]

def total (F : Arrow Bool Bool) (n : ℕ) := (slice (rows F) n).join (beyond n)

def extend (F : Arrow Bool Bool) (n : ℕ) : Arrow Bool Bool :=
  fun i x => if i < n then F i x else x

theorem extension (F : Arrow Bool Bool) (n : ℕ) :
    Runs bit bit (value (total F n)) (extend F n) := by
  intro i x
  rw [total,join,sup_app,above,slice_at,extend]
  by_cases h : i < n
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_right (Nat.not_le.mpr h),
      sup_eq_left.mpr (embed_bot_le _)]
    exact at_vector _ _
  rw [ite_eq_right h,ite_eq_right h,ite_eq_left (Nat.le_of_not_gt h),
    sup_eq_right.mpr (embed_bot_le _),vi]

theorem bounded (F : Arrow Bool Bool) (n : ℕ) :
    ∃ t : Term, (∃ G, Runs bit bit (value t) G) ∧
      ∀ i < n, ∀ x : Vector Bool i, value t •ₐ size i •ₐ name bit x = name bit (F i x) := by
  refine ⟨_,⟨_,extension F n⟩,?_⟩
  intro i h x
  exact (extension F n i x).trans (by rw [extend,ite_eq_left h])

end Hstar.Observation.Completion.ScottData.LeanVec
