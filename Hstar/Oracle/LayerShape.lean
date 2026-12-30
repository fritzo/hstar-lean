module

public import Hstar.Oracle.LayerTerms
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.FiniteConversion
import Hstar.Oracle.MergeSwitch

/-! # Finite polynomial shapes and the programs for a base and a recursive field
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation.Layer
open Shallow.Basis (concrete hd_pair tl_pair)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "R" => embed (Algebra.denote Term.inr)

open DataTerms
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

/-- Each atom is a singleton label. Choices are disjoint even when
the two labels are the same program. -/
inductive Shape where
  | atom (label : Term)
  | slot
  | either (left right : Shape)
  | both (left right : Shape)

namespace Shape

def layer : Shape → Family
  | .atom z => fun _ => {value z}
  | .slot => id
  | .either a b => sum a.layer b.layer
  | .both a b => product a.layer b.layer

def transformer : Shape → Term
  | .atom z => singleton z
  | .slot => .identity
  | .either a b => alternatives a.transformer b.transformer
  | .both a b => pairs a.transformer b.transformer

theorem regular (a : Shape) : Regular a.layer := by
  induction a with
  | atom => exact singleton_regular _
  | slot => exact variable_regular
  | either _ _ l r => exact l.sum r
  | both _ _ l r => exact l.product r

theorem presents (a : Shape) : Presents a.layer (value a.transformer) := by
  induction a with
  | atom => exact singleton_presents _
  | slot => exact identity_presents
  | either _ _ l r => exact l.sum r
  | both _ _ l r => exact l.product r

def based : Shape → Bool
  | .atom _ => true
  | .slot => false
  | .either a b => a.based || b.based
  | .both a b => a.based && b.based

def recursive : Shape → Bool
  | .atom _ => false
  | .slot => true
  | .either a b | .both a b => a.recursive || b.recursive

/-- A closed field tuple, used only when there is a base case. -/
def ground : Shape → Term
  | .atom z => z
  | .slot => .bottom
  | .either a b => if a.based then Term.inl ▹ a.ground else Term.inr ▹ b.ground
  | .both a b => Term.pair ▹ a.ground ▹ b.ground

/-- Fill recursive fields with a shared input, preferring a summand
that contains such a field. -/
def fill : Shape → Term
  | .atom z => Term.k ▹ z
  | .slot => .identity
  | .either a b => if a.recursive then Term.inl ◆ a.fill else Term.inr ◆ b.fill
  | .both a b => Reflection.Formal.push a.fill b.fill

/-- At a product project one field. At a sum use the tag. -/
def extract : Shape → Term
  | .atom _ => Term.k ▹ Term.k
  | .slot => .inr
  | .either a b => DataTerms.cases a.extract b.extract
  | .both a b =>
    if a.recursive then a.extract ◆ Reflection.Formal.first
    else b.extract ◆ Reflection.Formal.second

variable (a : Shape) {D : Set Completion}

theorem ground_mem (h : a.based) (D : Set Completion) : value a.ground ∈ a.layer D := by
  induction a with
  | atom => exact rfl
  | slot => contradiction
  | either a b l r =>
    rw [ground]
    split
    next m => exact Or.inl ⟨_,l m,(value_app ..).symm⟩
    next m =>
      simp only [based,m,Bool.false_or] at h
      exact Or.inr ⟨_,r h,(value_app ..).symm⟩
  | both a b l r =>
    rw [based,Bool.and_eq_true] at h
    refine ⟨_,l h.1,_,r h.2,?_⟩
    rw [ground,value_app,value_app]
    rfl

theorem fill_mem {x : Completion} (h : x ∈ D) : app (value a.fill) x ∈ a.layer D := by
  induction a with
  | atom z =>
    rw [fill,value_app,show value .k = K from rfl,k_apply]
    exact rfl
  | slot => rw [fill,show value .identity = I from rfl,identity_apply]; exact h
  | either a b l r =>
    rw [fill]
    split
    · rw [value_comp,comp_apply]
      exact Or.inl ⟨_,l,rfl⟩
    rw [value_comp,comp_apply]
    exact Or.inr ⟨_,r,rfl⟩
  | both a b l r =>
    rw [fill,Reflection.Merge.pair_at]
    exact ⟨_,l,_,r,rfl⟩

theorem cases_value (u v : Term) :
    value (DataTerms.cases u v) = Trees.casesOf (value u) (value v) := by
  simp only [DataTerms.cases,value_comp,value_app]
  rfl

theorem extract_ground (h : a.based) : app (value a.extract) (value a.ground) = K := by
  induction a with
  | atom z => rw [extract,value_app,show value .k = K from rfl,k_apply]
  | slot => contradiction
  | either a b l r =>
    rw [ground,extract,cases_value]
    split
    next m =>
      rw [value_app,show value .inl = Trees.leaf from rfl,Trees.cases_leaf]
      exact l m
    next m =>
      rw [value_app,show value .inr = R from rfl,DataPrograms.cases_right]
      exact r (by simpa [based,m] using h)
  | both a b l r =>
    rw [based,Bool.and_eq_true] at h
    have e : value (Term.pair ▹ a.ground ▹ b.ground) = pair (value a.ground) (value b.ground) := by
      rw [value_app,value_app]
      rfl
    rw [extract,ground,e]
    split
    · rw [value_comp,comp_apply,Reflection.Merge.value_first,hd_pair,l h.1]
    rw [value_comp,comp_apply,Reflection.Merge.value_second,tl_pair,r h.2]

theorem extract_fill (h : a.recursive) (x : Completion) :
    app (value a.extract) (app (value a.fill) x) = app R x := by
  induction a with
  | atom => contradiction
  | slot => rw [fill,show value .identity = I from rfl,identity_apply]; rfl
  | either a b l r =>
    rw [fill,extract,cases_value]
    split
    next m =>
      rw [value_comp,comp_apply,show value .inl = Trees.leaf from rfl,Trees.cases_leaf]
      exact l m
    next m =>
      rw [value_comp,comp_apply,show value .inr = R from rfl,DataPrograms.cases_right]
      exact r (by simpa [recursive,m] using h)
  | both a b l r =>
    rw [fill,Reflection.Merge.pair_at,extract]
    split
    next m => rw [value_comp,comp_apply,Reflection.Merge.value_first,hd_pair,l m]
    next m =>
      rw [value_comp,comp_apply,Reflection.Merge.value_second,tl_pair]
      exact r (by simpa [recursive,m] using h)

end Shape

end Hstar.Observation.Completion.Generation.Layer
