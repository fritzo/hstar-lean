module

public import Hstar.Oracle.WorkUniqueness
import Hstar.Oracle.UniqueProjection
import Hstar.Oracle.UniqueLimits
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.WorkTransitiveTerms

/-! # Native elimination and propagation of uniqueness independently of its presentation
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

structure Port where
  test : Term → Claim
  reject : Term → Claim
  pos : ∀ f, (test f).True ↔ UniqueFix v(f)
  neg : ∀ f, (reject f).True ↔ ¬ UniqueFix v(f)

def logical : Port where
  test := solve
  reject f := bad (atom f I) (atom I (K ▹ (Y ▹ f)))
  pos := solve_iff
  neg f := not_congr (solve_iff f)

namespace Port
variable (u : Port)
local notation "U" => u.test
local notation "N" => u.reject
local notation "L" => Saturate.l
local notation "R" => Saturate.r

def introRules : Bundle :=
  [one fun f => ⟨[],U (K ▹ f)⟩,
   two fun f g => ⟨[U (f ◆ g)],U (g ◆ f)⟩,
   one fun f => ⟨[U f],U (f ◆ f)⟩,one fun f => ⟨[U (f ◆ f)],U f⟩,
   two fun f g => ⟨[U f,.eq (g ◆ f) (f ◆ g)],U (f ◆ g)⟩,
   two fun f g => ⟨[.le f g,U g,.le (Y ▹ g) (Y ▹ f)],U f⟩]

theorem intro_ok : Certified u.introRules := by
  unfold introRules
  iterate 6 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  all_goals intro σ i; apply (u.pos _).mpr
  · rw [value_app]; exact UniqueFix.constant _
  · rw [value_comp]; apply UniqueFix.rotate
    simpa only [value_comp] using (u.pos _).mp i
  · rw [value_comp]; exact UniqueFix.square.mpr ((u.pos _).mp i)
  · apply UniqueFix.square.mp
    simpa only [value_comp] using (u.pos _).mp i
  · rw [value_comp]
    apply ((u.pos _).mp i.1).compose
    simpa only [Claim.True,value_comp] using (show (Claim.eq (σ 1 ◆ σ 0) (σ 0 ◆ σ 1)).True from i.2)
  obtain ⟨a,j,h⟩ := i
  have b := (u.pos _).mp j
  have e : v(Y ▹ σ 1) ≤ v(Y ▹ σ 0) := h
  rw [value_app,value_app] at e
  exact UniqueFix.iff_upper.mpr fun x k => (b.upper (k.trans (app_mono a le_rfl))).trans e

def elimination : Bundle :=
  [two fun f x => ⟨[U f,.le x (f ▹ x)],.le x (Y ▹ f)⟩,
   two fun f x => ⟨[U f,.eq (f ▹ x) x],.eq x (Y ▹ f)⟩,
   two fun f g => ⟨[U f,.eq (g ◆ f) (f ◆ g)],.eq (g ▹ (Y ▹ f)) (Y ▹ f)⟩,
   two fun f g => ⟨[U f,U g,.eq (g ◆ f) (f ◆ g)],.eq (Y ▹ f) (Y ▹ g)⟩,
   one fun f => ⟨[U f,strict f],.eq f BOT⟩,
   one fun f => ⟨[U f,.le I f],.eq (Y ▹ f) TOP⟩]

theorem elimination_ok : Certified u.elimination := by
  unfold elimination
  iterate 6 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  all_goals intro σ i; simp only [one,two,List.Forall,u.pos] at i
  all_goals simp only [one,two,Claim.True,strict,Tag.read,
    value_app,value_comp,DataTerms.value_bot,Merge.value_top] at i ⊢
  · exact i.1.upper i.2
  · exact i.1.solve i.2
  · exact i.1.commutes i.2
  · exact i.1.coincide i.2.1 i.2.2
  · exact i.1.strict i.2
  exact (expansive i.2).mp i.1

end Port
end Fixed

end Hstar.Observation.Completion.Reflection.Work
