module

public import Hstar.Oracle.FiniteAlphabet
import Hstar.Oracle.MergeSwitch
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Conversion certificates for a split data presentation
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Finite
open Shallow Generation DataTerms
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open Formal (first second pointwise push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)

/-- The last six equations are specific to this data presentation. -/
inductive Converts (a : Alphabet) : Term → Term → Prop where
  | extra {x y} : a.extra x y → Converts a x y
  | base {x y} : Formal.Converts x y → Converts a x y
  | symm {x y} : Converts a x y → Converts a y x
  | trans {x y z} : Converts a x y → Converts a y z → Converts a x z
  | ap {x y u v} : Converts a x y → Converts a u v → Converts a (x ▹ u) (y ▹ v)
  | under (x y) : Converts a ((unc ▹ x) ◆ y) (unc ▹ (x ◆ push first (y ◆ second)))
  | beta (x) : Converts a (pointwise ((unc ▹ x) ◆ second) first) (x ◆ push first second)
  | tagSeed : Converts a (a.inspect .top ◆ (Term.k ▹ a.z)) (Term.k ▹ Term.bottom)
  | tagNext : Converts a (a.inspect .top ◆ a.s) (Term.k ▹ Term.top)
  | cancel : Converts a (a.inspect .identity ◆ a.s) Term.identity
  | previous : Converts a (pointwise (a.prev ◆ second) (a.s ◆ first))
      (pointwise (Term.identity ◆ second) first)
  | seed (f b x) : Converts a (bin (a.fold ▹ f ▹ b) x (Term.k ▹ a.z)) (f ◆ x)
  | next (f b x y) : Converts a (bin (a.fold ▹ f ▹ b) x (a.s ◆ y))
      (bin b (bin (a.fold ▹ f ▹ b) x y) x)

variable {a : Alphabet} {x y : Term}

theorem Converts.sound (h : a.Valid) (d : Converts a x y) : value x = value y := by
  have split := h.toSplits
  induction d with
  | extra e => exact h.sound e
  | base e => exact e.sound
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | ap _ _ i j => rw [value_app,value_app,i,j]
  | under => exact Finite.under _ _
  | beta => exact Finite.beta _
  | tagSeed =>
    simp only [value_comp,value_inspect,value_app,value_bot]
    apply ext_app
    intro t
    change app (comp _ (app K _)) t = app (app K BOT) t
    rw [comp_apply,k_apply,split.inspect_seed,k_apply]
  | tagNext =>
    simp only [value_comp,value_inspect,value_app,Merge.value_top]
    apply ext_app
    intro t
    change app (comp _ _) t = app (app K TOP) t
    rw [comp_apply,split.inspect_next,top_apply,k_apply]
  | cancel =>
    rw [value_comp,value_inspect]
    exact split.back
  | previous =>
    simp only [value_point,value_comp,value_prev,Merge.value_first,Merge.value_second]
    apply ext_app
    intro t
    change app (app (app S _) _) t = app (app (app S (comp I tl)) hd) t
    simp only [subs_apply,comp_apply,Small.previous_at,split.inspect_next,identity_apply]
  | seed =>
    simp only [value_bin,value_app,value_fold,value_comp]
    apply ext_app
    intro t
    rw [Shallow.Basis.bin_at,comp_apply,show value .k = K from rfl,k_apply]
    exact split.isFold.seed _ _ _
  | next =>
    simp only [value_bin,value_app,value_fold,value_comp]
    apply ext_app
    intro t
    simp only [Shallow.Basis.bin_at,comp_apply]
    exact split.isFold.next _ _ _ _

end Hstar.Observation.Completion.Reflection.Finite
