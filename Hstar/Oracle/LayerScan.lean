module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.GuardedLayers
public import Hstar.Oracle.SamplingPositive

/-! # Restricting callbacks to an inductive datatype with a local decoder
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Generation.Layer
open Samples DataTerms
local notation "I" => embed (Algebra.denote Term.identity)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "B" => embed (Algebra.denote Term.b)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
/-- A layer transformer acts both on the support and on the known inputs.
These two implications have independent hypotheses. -/
structure Traverses (F : Family) (u : Completion) : Prop where
  support : ∀ ⦃D : Set Completion⦄ ⦃r⦄, Supported D r → Supported (F D) (app u r)
  keep : ∀ ⦃D : Set Completion⦄ ⦃r⦄, (∀ x ∈ D, Domain r x) → ∀ x ∈ F D, Domain (app u r) x

theorem Traverses.positive {F : Family} {u : Completion} (h : Traverses F u) : Positive u :=
  fun _ _ e => (h.support e).increase (h.keep fun _ d => d)

def transform (u f k : Completion) :=
  comp (app B (Orbit.shift k)) (comp (Orbit.shift (Orbit.shift f)) u)

def scan (u f k : Completion) := app Y (transform u f k)

theorem at_step (u f k r g x : Completion) :
    app (app (app (transform u f k) r) g) x =
      app (app (app u r) (comp g f)) (app k x) := by
  rw [transform,comp_apply,comp_apply]
  change app (app (comp _ _) _) _ = _
  rw [comp_apply,Orbit.shift_at,Orbit.shift_at,Orbit.shift,tran_apply]
  rfl

theorem at_scan (u f k g x : Completion) :
    app (app (scan u f k) g) x =
      app (app (app u (scan u f k)) (comp g f)) (app k x) := by
  conv_lhs => rw [scan,fixed_at,at_step]
  rfl

def Decoded (u f k : Completion) :=
  let a := app u (scan u f k)
  app a (comp k f) = app a I

variable {u f k r s : Completion}

theorem decoded_at (h : Decoded u f k) {x : Completion} (d : Domain (app u (scan u f k)) x) :
    app k (app f x) = x := by
  rw [← comp_apply,← domain_iff.mp d,h,domain_iff.mp d,identity_apply]

theorem reads_step {x : Completion} (h : app k (app f x) = x)
    (d : Domain (app u r) x) : Domain (app (transform u f k) r) (app f x) := by
  apply domain_iff.mpr
  intro g
  rw [at_step,h,domain_iff.mp d,comp_apply]

theorem supported_step {D : Set Completion} (e : Supported D (app u r)) :
    Supported (app f '' D) (app (transform u f k) r) := by
  intro a b d
  apply le_of_app_le
  intro x
  rw [at_step,at_step]
  apply app_mono _ le_rfl
  apply e
  intro y hy
  rw [comp_apply,comp_apply]
  exact d _ ⟨_,hy,rfl⟩

theorem scan_restriction (p : Positive u) (h : Decoded u f k) : Restriction (scan u f k) := by
  apply uses_self.mp
  apply Uses.fixed
  intro r d
  apply Supported.increase (supported_step (f := f) (p d))
  rintro _ ⟨x,hx,rfl⟩
  have e := reads_step (decoded_at h hx) hx
  rwa [show app (transform u f k) (scan u f k) = scan u f k from (fixed_at _).symm] at e

theorem transform_positive (p : Positive u) (h : comp k f = I) : Positive (transform u f k) := by
  intro r s d
  apply Supported.increase (supported_step (f := f) (p d))
  rintro _ ⟨x,hx,rfl⟩
  exact reads_step (by rw [← comp_apply,h,identity_apply]) hx

def scanTerm (u f dec : Term) :=
  Term.leastFixedPoint ▹ ((Term.b ▹ shift dec) ◆ shift (shift f) ◆ u)

theorem value_scan (u f dec : Term) :
    value (scanTerm u f dec) = scan (value u) (value f) (value dec) := by
  simp only [scanTerm,shift,value_app,value_comp]
  rfl

end Generation.Layer

end Hstar.Observation.Completion
