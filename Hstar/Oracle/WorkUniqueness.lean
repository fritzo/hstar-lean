module

import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.WorkSpelling
import Hstar.Oracle.WorkBridge

/-! # Two pointwise tests for uniqueness and a native test under inflation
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

def solve (f : Term) := seq (atom f I) (atom I (K ▹ (Y ▹ f)))
def bound (f : Term) := seq (order I f) (order I (K ▹ (Y ▹ f)))

theorem solve_iff (f : Term) : (solve f).True ↔ UniqueFix v(f) := by
  rw [solve,seq_iff,atom_value,atom_value]
  constructor
  · intro i
    apply UniqueFix.iff_fixed.mpr
    refine ⟨_,(UniqueFix.unfold _).symm,?_⟩
    intro x h
    have k := i.2.2 x
    simp only [holds_atom,constant_at,show v(I) = id from rfl,identity_apply] at k
    rw [value_app] at k
    exact k h
  intro i
  refine ⟨Form.atom _ _,Form.atom _ _,fun x h => ?_⟩
  rw [holds_atom,show v(I) = id from rfl,identity_apply] at h
  rw [holds_atom,show v(I) = id from rfl,identity_apply,constant_at,value_app]
  exact i.solve h

theorem bound_iff (f : Term) : (bound f).True ↔ UniqueFix v(f) := by
  rw [bound,seq_iff,UniqueFix.iff_upper]
  have h : (∀ e, Flat.Holds v(order I f) e → Flat.Holds v(order I (K ▹ (Y ▹ f))) e) ↔
      ∀ x, x ≤ app v(f) x → x ≤ app yc v(f) := by
    simp only [order_at,constant_at,show v(I) = id from rfl,identity_apply]
    rw [value_app]
    rfl
  exact ⟨fun i => h.mp i.2.2,fun i => ⟨order_form _ _,order_form _ _,h.mpr i⟩⟩

theorem expansive {f : Completion} (i : id ≤ f) : UniqueFix f ↔ app yc f = top := by
  constructor
  · intro h
    exact le_antisymm (le_embed_top _) (h.upper ((identity_apply _).ge.trans (app_mono i le_rfl)))
  intro h
  apply UniqueFix.iff_upper.mpr
  exact fun x _ => (le_embed_top x).trans_eq h.symm

theorem closed_iff (f : Completion) :
    UniqueFix (app vc f) ↔ app yc f = top := by
  have t : id ≤ app vc f :=
    le_of_app_le fun x => (identity_apply x).le.trans (le_closure _ _)
  rw [expansive t]
  have e : app yc (app vc f) = app yc f := by
    refine le_antisymm (Y_le (closure_fixed (UniqueFix.unfold f).ge).le) (app_mono le_rfl ?_)
    exact le_of_app_le fun x =>
      (app_mono le_rfl (le_closure _ _)).trans (map_closure_le _ _)
  rw [e]

theorem top_iff {f : Completion} (h : f ≤ comp f f) :
    UniqueFix f ↔ app f top ≤ app yc f := by
  constructor
  · intro u
    have t := app_mono h (le_refl top)
    rw [comp_apply] at t
    exact u.upper t
  intro t
  exact UniqueFix.iff_upper.mpr fun x i =>
    i.trans ((app_mono le_rfl (le_embed_top _)).trans t)

theorem constant_iff {f : Completion} (h : comp f f = f) :
    UniqueFix f ↔ app f top ≤ app f bot := by
  rw [top_iff h.ge]
  have t : app yc f = app f bot := by
    refine le_antisymm (Y_le ?_) ((app_mono le_rfl (embed_bot_le _)).trans_eq (UniqueFix.unfold _).symm)
    rw [← comp_apply,h]
  rw [t]

end Fixed

end Hstar.Observation.Completion.Reflection.Work
