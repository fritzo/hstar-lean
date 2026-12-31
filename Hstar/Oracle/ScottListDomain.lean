module

public import Hstar.Oracle.ScottListExact
public import Hstar.Oracle.RelabelRestriction
import Hstar.Oracle.MergeSwitch
import Hstar.Oracle.CompletedOrder

/-! # Lifting any equation on elements to one equation for finite lists -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "I" => Term.identity
local notation "K" => Term.k

open Reflection
open Formal (push)
open Merge (pair_at)
open Shallow.Basis (concrete)

def lists (X : Set Completion) : Set Completion :=
  {t | ∃ xs, (∀ a ∈ xs, a ∈ X) ∧ t = encode xs}

def map (f : Term) := fold K (cons ◆ f)

theorem map_at (f : Term) (xs : List Completion) :
    value (map f) •ₐ encode xs = encode (xs.map (app (value f))) := by
  induction xs with
  | nil => rw [map,encode,empty,List.map_nil,encode]
  | cons a xs ih =>
    rw [encode,map,full,value_comp,comp_apply,← map,ih,List.map_cons,encode]
    rfl

theorem same {a b t u : Completion} : put a t = put b u ↔ a = b ∧ t = u := by
  constructor
  · intro j
    have l := congrArg (app (value head)) j
    have r := congrArg (app (value rest)) j
    rw [head_at,head_at] at l
    rw [rest_at,rest_at] at r
    exact ⟨l,r⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem agreement (f g : Term) (xs : List Completion) :
    value (map f) •ₐ encode xs = value (map g) •ₐ encode xs ↔
      ∀ a ∈ xs, value f •ₐ a = value g •ₐ a := by
  rw [map_at,map_at]
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,encode,same,ih,List.forall_mem_cons]

def validate (f : Term) := push done (push rebuild (map f))
def target (g : Term) := push (K ▹ I) (push I (map g))

theorem membership (f g : Term) :
    lists (Relabel.Equalizer (value f) (value g)) =
      Relabel.Equalizer (value (validate f)) (value (target g)) := by
  ext t
  change _ ↔ value (validate f) •ₐ t = value (target g) •ₐ t
  rw [validate,target,pair_at,pair_at,pair_at,pair_at,Cut.OpenModel.pair_eq,
    Cut.OpenModel.pair_eq,value_app,vk,vi,← and_assoc,ScottData.exact]
  constructor
  · rintro ⟨xs,h,rfl⟩
    exact ⟨⟨xs,rfl⟩,(agreement ..).mpr h⟩
  rintro ⟨⟨xs,rfl⟩,h⟩
  exact ⟨xs,(agreement ..).mp h,rfl⟩

end Hstar.Observation.Completion.ScottData
