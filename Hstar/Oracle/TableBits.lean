module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.FiniteConversion
public import Hstar.Oracle.TableExamples
import Hstar.Oracle.MergeSwitch

/-! # An exact finite representation of monotone Boolean tables
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.TableLaws
open Shallow.Basis (concrete hd_pair tl_pair)
open Reflection.Formal (first second pointwise push)
open Reflection.Merge (value_first value_second point_at pair_at)
open DataTerms
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)

def bit : Bool → Completion
  | false => BOT
  | true => I

def input (x : Cube) := pair (bit x.1) (pair (bit x.2.1) (bit x.2.2))

theorem bit_order (a b : Bool) : bit a ≤ bit b ↔ a ≤ b := by
  have n : ¬ I ≤ BOT := fun h =>
    Plotkin.idB_ne_bot (embedding.injective (le_antisymm h (embed_bot_le _)))
  cases a <;> cases b <;> simp [bit,n,embed_bot_le]

theorem pair_order (a b c d : Completion) :
    pair a b ≤ pair c d ↔ a ≤ c ∧ b ≤ d := by
  constructor
  · intro h
    have u := app_mono (le_refl concrete.hd) h
    have v := app_mono (le_refl concrete.tl) h
    rw [hd_pair,hd_pair] at u
    rw [tl_pair,tl_pair] at v
    exact ⟨u,v⟩
  exact fun h => app_mono (app_mono le_rfl h.1) h.2

theorem input_order (a b : Cube) : input a ≤ input b ↔ a ≤ b := by
  rw [input,input,pair_order,pair_order,bit_order,bit_order,bit_order]
  rfl

theorem input_injective : Function.Injective input :=
  fun a b e => le_antisymm ((input_order a b).mp e.le) ((input_order b a).mp e.ge)

def Implements (t : Term) (f : Cube → Cube) :=
  ∀ x, app (value t) (input x) = input (f x)

theorem Implements.monotone {t : Term} {f : Cube → Cube} (h : Implements t f) : Monotone f := by
  intro a b e
  rw [← input_order,← h,← h]
  exact app_mono le_rfl ((input_order a b).mpr e)

theorem bit_join (a b : Bool) : bit (a ⊔ b) = bit a ⊔ bit b := by
  cases a <;> cases b
  · exact (sup_idem _).symm
  · exact (sup_eq_right.mpr (embed_bot_le _)).symm
  · exact (sup_eq_left.mpr (embed_bot_le _)).symm
  · exact (sup_idem _).symm

theorem bit_meet (a b : Bool) : bit (a ⊓ b) = app (bit a) (bit b) := by
  cases a <;> cases b
  · exact (bot_apply _).symm
  · exact (bot_apply _).symm
  · exact (identity_apply _).symm
  · exact (identity_apply _).symm

def split (x a b : Term) := a.join (pointwise x b)

theorem split_at (x a b : Term) (e : Completion) (f : Bool → Bool) (m : Monotone f)
    {i : Bool} (v : app (value x) e = bit i)
    (l : app (value a) e = bit (f false)) (h : app (value b) e = bit (f true)) :
    app (value (split x a b)) e = bit (f i) := by
  have eq : f false ⊔ (i ⊓ f true) = f i := by
    cases i
    · simp
    exact sup_eq_right.mpr (m (by decide : false ≤ true))
  have j (u t : Term) : value (u.join t) = value u ⊔ value t := by
    rw [Term.join,value_app,value_app]
    exact j_apply _ _
  rw [split,j,sup_app,point_at,v,l,h,← bit_meet,← bit_join,eq]

end Hstar.Observation.Completion.TableLaws
