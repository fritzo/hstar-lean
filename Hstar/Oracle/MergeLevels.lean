module

public import Hstar.Oracle.MergePair
public import Hstar.Oracle.MergePromotion
import Hstar.Oracle.CompletedOrder

/-! # One finite binary program per pair of ranks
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

def lift (f : Term) :=
  let a := pointwise (first ◆ first) (first ◆ second)
  let b := pointwise (second ◆ first) (second ◆ second)
  curry ▹ (curry ▹ pointwise (f ◆ a) b)

theorem lift_at (f : Term) (x y w : Completion) :
    app (app (app (value (lift f)) x) y) w =
    app (app (value f) (app x (app hd w))) (app y (app tl w)) := by
  simp only [lift,curry_at,point_at,value_comp,comp_apply,value_first,value_second,
    hd_pair,tl_pair]

def Combines (n : ℕ) (f : Term) (op : Prop → Prop → Prop) :=
  ∀ x y, Holds n (app (app (value f) x) y) ↔ op (Holds n x) (Holds n y)

theorem disjunction {n : ℕ} {f : Term} (h : Combines n f And) :
    Combines (n+1) (lift f) Or := by
  intro x y
  rw [holds_step,holds_step n x,holds_step n y]
  unfold Combines at h
  simp only [lift_at,h]
  constructor
  · intro a
    by_cases b : ∀ t, ¬ Holds n (app x t)
    · exact Or.inl b
    obtain ⟨t,e⟩ := not_forall.mp b
    exact Or.inr fun u m => a (pair t u) (by rw [hd_pair,tl_pair]; exact ⟨not_not.mp e,m⟩)
  exact fun a w m => a.elim (fun l => l _ m.1) (fun r => r _ m.2)

theorem conjunctionLift {n : ℕ} {f : Term} (h : Combines n f Or) :
    Combines (n+1) (lift f) And := by
  intro x y
  rw [holds_step,holds_step n x,holds_step n y]
  unfold Combines at h
  simp only [lift_at,h]
  constructor
  · intro a
    exact ⟨fun u b => a (pair u u) (Or.inl (by rwa [hd_pair])),
      fun u b => a (pair u u) (Or.inr (by rwa [tl_pair]))⟩
  exact fun a w m => m.elim (a.1 _) (a.2 _)

def same : ℕ → Term
  | 0 => zero
  | 1 => one
  | n+2 => lift (lift (same n))

theorem same_spec : ∀ n, Combines n (same n) And
  | 0 => zero_at
  | 1 => one_spec
  | n+2 => conjunctionLift (disjunction (same_spec n))

def merge (m n : ℕ) :=
  let k := max m n
  curry ▹ pointwise (same k ◆ pad (k-m) m ◆ first) (pad (k-n) n ◆ second)

theorem merge_at (m n : ℕ) (x y : Completion) :
    Holds (max m n) (app (app (value (merge m n)) x) y) ↔ Holds m x ∧ Holds n y := by
  have a (r k : ℕ) (h : r ≤ k) (z : Completion) :
      Holds k (app (value (pad (k-r) r)) z) ↔ Holds r z := by
    simpa only [Nat.add_sub_of_le h] using pad_at (k-r) r z
  rw [merge,curry_at,point_at,value_comp,comp_apply,value_comp,comp_apply,value_comp,
    comp_apply,value_first,value_second,hd_pair,tl_pair,same_spec,
    a m _ (le_max_left _ _),a n _ (le_max_right _ _)]

end Hstar.Observation.Completion.Reflection.Merge
