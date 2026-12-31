module

public import Hstar.Oracle.PresentedFamily
import Hstar.Oracle.ListCasesByLength
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.MergeSwitch

/-! # A uniform pair of programs recognizes vectors at a prescribed length -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "C" => Term.c
local notation "P" => Term.pair

open Reflection.Formal (push)
open Reflection.Merge (pair_at)
open Cut.OpenModel (pair_eq)

def size (n : ℕ) := encode (List.replicate n (value I))

theorem size_zero : size 0 = value K := rfl

theorem size_succ (n : ℕ) : size (n+1) = put (value I) (size n) := by
  rw [size,List.replicate_succ,encode]; rfl

theorem sizes (x : Completion) : x ∈ lengths ↔ ∃ n, x = size n := by
  constructor
  · rintro ⟨xs,k,rfl⟩
    refine ⟨xs.length,?_⟩
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.forall_mem_cons] at k
      rw [List.length_cons,size_succ,encode,ih k.2,Set.mem_singleton_iff.mp k.1]
  rintro ⟨n,rfl⟩
  refine ⟨_,?_,rfl⟩
  intro a i
  exact (List.mem_replicate.mp i).2

theorem unique_size {n m : ℕ} (h : size n = size m) : n = m := by
  have w := congrArg (app (value (check n))) h
  by_contra k
  rw [size,size,by_length,by_length,List.length_replicate,List.length_replicate,
    ite_eq_left rfl,ite_eq_right k] at w
  exact Plotkin.idB_ne_bot (embedding.injective w)

def count := fold K (K ▹ (cons ▹ I))

theorem count_at (xs : List Completion) : value count •ₐ encode xs = size xs.length := by
  induction xs with
  | nil => rw [count,encode,empty]; rfl
  | cons a xs ih =>
    rw [count,encode,full,value_app,vk,value_app,← count,ih,List.length_cons,size_succ]
    rfl

def vectors (X : Set Completion) (n : Completion) := {x ∈ lists X | value count •ₐ x = n}

def vectorGuard {X : Set Completion} (p : Equation X) : Guards lengths (vectors X) where
  left := K ▹ push p.list.left count
  right := C ▹ (P ◆ p.list.right)
  guard := by
    intro n _ t
    rw [value_app,value_app,vk,vc,value_comp,comp_apply,pair_at]
    change (_ ∧ _) ↔ pair _ _ = pair _ _
    rw [pair_eq,← p.list.atPoint]

end Hstar.Observation.Completion.ScottData
