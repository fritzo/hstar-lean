module

import Hstar.Oracle.LoopDomain
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.WorkExtension
import Hstar.Oracle.WorkFusion
import Hstar.Oracle.WorkSpelling

/-! # Equations for callback and mask observations with no logical premises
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
namespace Fusion
open Samples
local notation "B" => Term.b
local notation "S" => Term.s
local notation "J" => Term.j

local notation "ic" => Completion.embed (Algebra.denote Term.identity)
local notation "sc" => Completion.embed (Algebra.denote Term.s)
local notation "bc" => Completion.embed (Algebra.denote Term.b)
local notation "yc" => Completion.embed (Algebra.denote Term.leastFixedPoint)
open Loop.Ground (scott)
def maskTerm := J ◆ (B ▹ D)
def mask (f : Term) := maskTerm ▹ f
def callback := Loop.tape scott

theorem mask_value (f : Term) :
    v(mask f) = app (Completion.embed (Algebra.denote J)) (comp (Completion.embed Behavior.div) v(f)) := by
  rw [mask,maskTerm,value_app,value_comp,comp_apply,value_app]
  rfl

theorem byMask (f : Term) : Restriction v(mask f) := by
  rw [mask_value]
  exact masked _

theorem byCallback : Restriction v(callback) := Loop.restriction (a := Delta.alphabet) Exchange.validOrbit

def usingScope (r : Term → Term) : Bundle :=
  [one fun p => ⟨[],.eq (r p ◆ r p) (r p)⟩,
   two fun p f => ⟨[],.eq ((r p ◆ (S ▹ f)) ◆ r p) (r p ◆ (S ▹ f))⟩,
   two fun p f => ⟨[],.eq ((r p ◆ (B ▹ f)) ◆ r p) (r p ◆ (B ▹ f))⟩,
   two fun p f => ⟨[],.eq (Y ▹ (r p ◆ (S ▹ f))) (r p ▹ (Y ◆ f))⟩]

theorem scope_ok {r : Term → Term} (i : ∀ t, Restriction v(r t)) :
    Certified (usingScope r) := by
  unfold usingScope
  iterate 4 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  all_goals intro σ _; simp only [one,two,Claim.True,value_app,value_comp]
  · exact (i _).idem
  · exact lift (i _).subst _
  · exact post (i _).subst _
  exact solve (i _).subst _

def callbacks : Bundle :=
  [ground ⟨[],.eq (callback ◆ callback) callback⟩,
   one fun f => ⟨[],.eq ((callback ◆ (S ▹ f)) ◆ callback) (callback ◆ (S ▹ f))⟩,
   one fun f => ⟨[],.eq ((callback ◆ (B ▹ f)) ◆ callback) (callback ◆ (B ▹ f))⟩,
   one fun f => ⟨[],.eq (Y ▹ (callback ◆ (S ▹ f))) (callback ▹ (Y ◆ f))⟩,
   two fun f x => ⟨[],.eq (callback ▹ (f ◆ (callback ▹ x))) (callback ▹ (f ◆ x))⟩,
   two fun f x => ⟨[],.eq (callback ▹ (S ▹ f ▹ (callback ▹ x))) (callback ▹ (S ▹ f ▹ x))⟩]

theorem callbacks_ok : Certified callbacks := by
  unfold callbacks
  iterate 6 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  all_goals intro σ _; simp only [one,two,ground,Claim.True,value_app,value_comp]
  · exact byCallback.idem
  · exact lift byCallback.subst _
  · exact post byCallback.subst _
  · exact solve byCallback.subst _
  · exact byCallback.subst.post _ _
  exact byCallback.subst _ _

end Fusion

end Hstar.Observation.Completion.Reflection.Work
