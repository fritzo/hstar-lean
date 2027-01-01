module

public import Hstar.Projection.Replays
public import Hstar.Oracle.LeanVectorValues
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Realizing Lean operations on Scott data

The same raw programs implement the operations at every length and
every element encoding. Observation is inserted only at comparison.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection
open Reflection Work TraceTest
open DataTerms (value value_app value_comp)
open Cut (numeral num_inj)
open ScottData (encode put cons vk vi vb vc vs)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "B" => Term.b
local notation "C" => Term.c
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "R" => Term.inr

theorem read_fold (z h : Term) (x : Completion) :
    value (fold z h) •ₐ x = x •ₐ value z •ₐ (value h •ₐ value (fold z h)) := by
  have k : value (fold z h) =
      value ((Term.s ▹ (C ▹ I ▹ z)) ◆ K ◆ h) •ₐ value (fold z h) := by
    rw [fold,value_app]
    exact UniqueFix.unfold _
  conv_lhs => rw [k]
  simp only [value_comp,value_app,comp_apply,vs,vc,vi,vk]

theorem read_cell (z op : Term) (a t : Completion) :
    value (listFold z op) •ₐ put a t =
      value op •ₐ a •ₐ (value (listFold z op) •ₐ t) := by
  rw [listFold,read_fold,ScottData.put_at]
  simp only [pre,value_comp,value_app,comp_apply,vc,vb]

theorem read_empty (z op : Term) :
    value (listFold z op) •ₐ value K = value z := by
  rw [listFold,read_fold,vk]

theorem read_map (f : Term) (xs : List Completion) :
    value (mapList f) •ₐ encode xs = encode (xs.map (app (value f))) := by
  induction xs with
  | nil => rw [mapList,encode,read_empty]; rfl
  | cons a l ih =>
    rw [mapList,encode,read_cell,value_comp,comp_apply,← mapList,ih,List.map_cons,encode]
    rfl

theorem succ_at (n : ℕ) : value R •ₐ numeral n = numeral (n+1) := app_embed _ _

theorem select_succ (n : ℕ) (x y : Completion) :
    numeral (n+1) •ₐ x •ₐ y = y •ₐ numeral n := by
  rw [← succ_at]
  have h (a b c : Completion) :
      embed (Algebra.denote R) •ₐ a •ₐ b •ₐ c = c •ₐ a := by
    approximate_completion
    exact Behavior.inr_apply _ _ _
  exact h _ _ _

theorem read_lookup (f : Term) (xs : List Completion) (i : ℕ) (h : i < xs.length) :
    value (lookup f) •ₐ encode xs •ₐ numeral i = value f •ₐ xs[i] := by
  induction xs generalizing i with
  | nil => cases h
  | cons a xs ih =>
    rw [lookup,encode,read_cell,value_comp,comp_apply,← lookup]
    change pair _ _ •ₐ _ = _
    rw [Horn.pair_at]
    cases i with
    | zero => exact vk _ _
    | succ i =>
      rw [select_succ]
      exact ih i (Nat.lt_of_succ_lt_succ h)

universe u v
variable {α : Type u} {β : Type v}

/-- A finite witness for a Lean function on the given representations. -/
structure Realizer (a : α → Completion) (b : β → Completion) (F : α → β) where
  term : Term
  run : ∀ x, value term •ₐ a x = b (F x)

def listName (a : α → Completion) (xs : List α) := encode (xs.map a)

variable {a : α → Completion} {b : β → Completion} {F : α → β}

def Realizer.map (p : Realizer a b F) :
    Realizer (listName a) (listName b) (List.map F) where
  term := mapList p.term
  run xs := by
    rw [listName,read_map,listName]
    apply congrArg encode
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,p.run,ih]

theorem Realizer.vector (p : Realizer a b F) {n : ℕ} (xs : Vector α n) :
    value (mapList p.term) •ₐ ScottData.LeanVec.name a xs =
      ScottData.LeanVec.name b (xs.map F) := by
  rw [ScottData.LeanVec.name,ScottData.LeanVec.name,Vector.toList_map]
  exact p.map.run xs.toList

theorem Realizer.get (p : Realizer a b F) {n : ℕ} (xs : Vector α n) (i : Fin n) :
    value (lookup p.term) •ₐ ScottData.LeanVec.name a xs •ₐ numeral i.val =
      b (F (xs.get i)) := by
  rw [ScottData.LeanVec.name,read_lookup _ _ _ (by simp),
    List.getElem_map,Vector.getElem_toList,p.run]
  rfl

theorem read_add (m n : ℕ) :
    value addition •ₐ numeral m •ₐ numeral n = numeral (m+n) := by
  induction m with
  | zero =>
    rw [addition,read_fold,show numeral 0 = value K from rfl,vk,vi,Nat.zero_add]
  | succ m ih =>
    rw [addition,read_fold,select_succ,← addition,post,value_app,vb,post,value_app,vb,
      ih,succ_at,Nat.succ_add]

theorem read_mul (m n : ℕ) :
    value multiply •ₐ numeral m •ₐ numeral n = numeral (m*n) := by
  induction m with
  | zero =>
    rw [multiply,read_fold,show numeral 0 = value K from rfl,vk,value_app,vk,Nat.zero_mul]
    rfl
  | succ m ih =>
    rw [multiply,read_fold,select_succ,← multiply,post,value_app,vb,value_app,vs,
      ih,read_add,Nat.succ_mul,Nat.add_comm]

theorem lists_iff (f g : Completion) :
    value lists •ₐ f = value lists •ₐ g ↔ ∀ xs, f •ₐ encode xs = g •ₐ encode xs := by
  have aux (xs ys : List Completion) :
      run (value cons) (encode ys) xs = encode (xs.reverse ++ ys) := by
    induction xs generalizing ys with
    | nil => rfl
    | cons a xs ih =>
      rw [run,List.reverse_cons,List.append_assoc]
      exact ih (a :: ys)
  rw [lists,observe_value,test_eq]
  have k (l : List Completion) : run (value cons) (value K) l = encode l.reverse := by
    simpa only [List.append_nil,encode] using aux l []
  simp only [k]
  exact ⟨fun h xs => by simpa only [List.reverse_reverse] using h xs.reverse,fun h l => h _⟩

theorem numbers_iff (f g : Completion) :
    value numbers •ₐ f = value numbers •ₐ g ↔ ∀ n, f •ₐ numeral n = g •ₐ numeral n := by
  have aux (xs : List Completion) (n : ℕ) :
      run (value next) (numeral n) xs = numeral (n + xs.length) := by
    induction xs generalizing n with
    | nil => rfl
    | cons a xs ih =>
      have step : value next •ₐ a •ₐ numeral n = numeral (n+1) := by
        rw [next,value_app,vk,succ_at]
      rw [run,step,ih,List.length_cons,Nat.add_right_comm,Nat.add_assoc]
  rw [numbers,observe_value,test_eq]
  have k (l : List Completion) : run (value next) (value K) l = numeral l.length := by
    simpa only [Nat.zero_add,show numeral 0 = value K from rfl] using aux l 0
  simp only [k]
  exact ⟨fun h n => by simpa only [List.length_replicate] using h (List.replicate n (value K)),
    fun h l => h _⟩

end Hstar.Observation.Completion.Projection
