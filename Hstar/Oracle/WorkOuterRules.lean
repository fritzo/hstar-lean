module

import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.WorkBridge
public import Hstar.Oracle.WorkLogic
public import Hstar.Oracle.WorkOuter
import Hstar.Oracle.WorkNegative
import Hstar.Oracle.WorkOuterTest

/-! # Results on existing applications and two constant-cost probes of formula shape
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
namespace Outer
open Shallow.Basis (hd_pair tl_pair push_at)
local notation "bot" => Completion.embed (⊥ : Behavior)
local notation "top" => Completion.embed (Top.top : Behavior)
local notation "kc" => Completion.embed (Algebra.denote K)
local notation "yc" => Completion.embed (Algebra.denote Y)
local notation "C" => Term.c

open Horn (pair_at)
variable {p : Term}

theorem value_pair (a : Paired v(p)) : v(p) ≤ v(K ▹ D) := by
  apply le_of_app_le
  intro e
  obtain ⟨x,y,h⟩ := a e
  rw [constant_at]
  apply (strict_div _).mp
  rw [h,Horn.pair_at,bot_apply,bot_apply]

theorem bounded (h : (formed p).True) (e : Completion) :
    ¬ v(TOP) ≤ app v(p) e := by
  obtain ⟨_,d⟩ := (show Form v(p) from h) e
  rw [Merge.value_top]
  exact fun j => proper d (le_antisymm (le_embed_top _) j)

theorem refresh (h : (formed p).True) :
    Form (app kc (app yc v(p))) := by
  intro e
  rw [k_apply,UniqueFix.unfold]
  exact (show Form v(p) from h) _

theorem fixed (h : (proves p).True) : (strict (Y ▹ p)).True := by
  change app v(Y ▹ p) v(BOT) = v(BOT)
  rw [value_app,DataTerms.value_bot,show v(Y) = yc from rfl,UniqueFix.unfold]
  exact (paired_iff (proof_form p h) _).mp (paired_proof h)

def tests : Bundle :=
  [one fun p => ⟨[formed p],.no .closure p⟩,
   one fun p => ⟨[formed p],.nle TOP (p ▹ TOP)⟩,
   one fun p => ⟨[formed p],.eq (Y ◆ p) (C ▹ p ▹ BOT)⟩,
   one fun p => ⟨[formed p],formed (K ▹ (Y ▹ p))⟩,
   one fun p => ⟨[formed p,strict (p ▹ BOT)],.eq (push (lhs p) (rhs p)) p⟩,
   one fun p => ⟨[formed p,.no .strict (p ▹ BOT)],.eq (K ◆ Y ◆ p) p⟩,
   one fun p => ⟨[truth p,strict (p ▹ BOT)],proves p⟩]

theorem tests_ok : Certified tests := by
  unfold tests
  iterate 7 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  · exact fun σ i => closure i
  · intro σ h
    change ¬ v(TOP) ≤ v(σ 0 ▹ TOP)
    rw [value_app]
    exact bounded h _
  · exact fun σ i => once i
  · intro σ h
    change Form v(K ▹ (Y ▹ σ 0))
    rw [value_app,value_app]
    exact refresh h
  · exact fun σ i => recover ((visible i.1 BOT).mpr i.2)
  · exact fun σ i => stripped i.1 (mt (visible i.1 BOT).mp i.2)
  exact fun σ i => introduce i.1 ((visible i.1.1 BOT).mpr i.2)

def exports : Bundle :=
  [one fun p => ⟨[proves p],.eq (push (lhs p) (rhs p)) p⟩,
   one fun p => ⟨[proves p],.le p (K ▹ D)⟩,
   one fun p => ⟨[proves p],.eq (Y ◆ p) BOT⟩,
   one fun p => ⟨[proves p],strict (Y ▹ p)⟩,
   one fun p => ⟨[proves p],strict (p ▹ BOT)⟩]

theorem exports_ok : Certified exports := by
  unfold exports
  iterate 5 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  · exact fun σ i => recover (paired_proof i)
  · exact fun σ i => value_pair (paired_proof i)
  · exact fun σ i => atBottom (paired_proof i)
  · exact fun σ i => fixed i
  exact fun σ i => (visible (proof_form _ i) _).mp (paired_proof i)

def outputs : Bundle :=
  [two fun p x => ⟨[proves p],strict (p ▹ x)⟩,
   two fun p x => ⟨[formed p,strict (p ▹ x)],.no .unique (p ▹ x)⟩,
   two fun p x => ⟨[formed p,.no .strict (p ▹ x)],.yes .unique (p ▹ x)⟩,
   two fun p x => ⟨[formed p,.yes .unique (p ▹ x)],.no .strict (p ▹ BOT)⟩,
   two fun p x => ⟨[formed p,.no .unique (p ▹ x)],strict (p ▹ BOT)⟩]

theorem outputs_ok : Certified outputs := by
  unfold outputs
  iterate 5 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  · exact fun σ i => (visible (proof_form _ i) _).mp (paired_proof i)
  · exact fun σ i j => (unique i.1 _).mp j ((visible i.1 _).mpr i.2)
  · exact fun σ i => (unique i.1 _).mpr (mt (visible i.1 _).mp i.2)
  · exact fun σ i => mt (visible i.1 BOT).mpr ((unique i.1 _).mp i.2)
  exact fun σ i => (visible i.1 BOT).mp (Classical.byContradiction (mt (unique i.1 _).mpr i.2))

end Outer

end Hstar.Observation.Completion.Reflection.Work
