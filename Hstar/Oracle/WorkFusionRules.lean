module

import Hstar.Oracle.SamplingNucleus
import Hstar.Oracle.MaskMeet
public import Hstar.Oracle.WorkExtension
import Hstar.Oracle.WorkFusion
import Hstar.Oracle.WorkSpelling

/-! # Two-argument recursion and restriction clauses in native program order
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
open Samples Samples.Deflation
local notation "B" => Term.b
local notation "S" => Term.s
local notation "J" => Term.j
local notation "H" => hullTerm
local notation "ic" => Completion.embed (Algebra.denote Term.identity)
local notation "sc" => Completion.embed (Algebra.denote Term.s)
local notation "bc" => Completion.embed (Algebra.denote Term.b)
local notation "yc" => Completion.embed (Algebra.denote Term.leastFixedPoint)

def transport : Bundle :=
  [two fun r f => ⟨[.le (r ◆ f) ((r ◆ f) ◆ r)],.le (r ▹ (Y ▹ f)) (Y ▹ (r ◆ f))⟩,
   two fun r f => ⟨[.le ((r ◆ f) ◆ r) (r ◆ f)],.le (Y ▹ (r ◆ f)) (r ▹ (Y ▹ f))⟩,
   two fun r f => ⟨[.eq ((r ◆ f) ◆ r) (r ◆ f)],.eq (Y ▹ (r ◆ f)) (r ▹ (Y ▹ f))⟩,
   one fun f => ⟨[],.eq (Y ▹ (S ▹ f)) (Y ◆ f)⟩]

theorem transport_ok : Certified transport := by
  unfold transport
  iterate 4 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  all_goals intro σ i; simp only [two,one,List.Forall,Claim.True,value_app,value_comp,
    show v(Y) = yc from rfl,show v(S) = sc from rfl] at i ⊢
  · exact forward i
  · exact backward i
  · exact equality i
  exact point _

def deflations : Bundle :=
  [one fun p => ⟨[.le p I],.le (H ▹ p) I⟩,
   two fun p q => ⟨[],.eq (H ▹ (p.join q)) ((H ▹ p).join (H ▹ q))⟩,
   two fun p q => ⟨[.le p I,.le q I],.eq (H ▹ (p ◆ q)) ((H ▹ p) ◆ (H ▹ q))⟩,
   two fun p q => ⟨[.le p I,.le q I],.eq (p ◆ q) (q ◆ p)⟩,
   two fun p q => ⟨[.le p I,.le q I],.eq (p ▹ q) ((p ▹ I) ◆ q)⟩,
   two fun p q => ⟨[.le p I,.le q I],.eq ((p ◆ q) ▹ I) ((p ▹ I) ◆ (q ▹ I))⟩,
   one fun p => ⟨[.le p I,.le (p ◆ padTerm) (padTerm ◆ p)],.eq (H ▹ p) p⟩,
   one fun p => ⟨[.le p I,.eq (H ▹ p) p],.le (p ◆ padTerm) (padTerm ◆ p)⟩]

theorem deflations_ok : Certified deflations := by
  unfold deflations
  iterate 8 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  all_goals intro σ i; simp only [one,two,List.Forall,Claim.True,value_app,value_comp,
    join_value,hull_exact,show v(I) = ic from rfl] at i ⊢
  · exact inside i
  · exact hull_sup _ _
  · exact hull_comp i.1 i.2
  · exact commute_comp i.1 i.2
  · exact apply_as_comp i.1 i.2
  · exact point_comp i.1 i.2
  · apply (fixed i.1).mpr
    apply (restriction_iff i.1).mpr
    have e := i.2
    rw [padTerm,value_app] at e
    exact e
  rw [padTerm,value_app]
  exact (restriction_iff i.1).mp ((fixed i.1).mp i.2)

def scopes : Bundle :=
  [two fun p f => ⟨[.le p I],.eq (Y ▹ ((H ▹ p) ◆ (S ▹ f))) ((H ▹ p) ▹ (Y ◆ f))⟩,
   two fun p f => ⟨[.le p I],.eq (((H ▹ p) ◆ (B ▹ f)) ◆ (H ▹ p)) ((H ▹ p) ◆ (B ▹ f))⟩,
   two fun p f => ⟨[.le p I],.eq (((H ▹ p) ◆ (S ▹ f)) ◆ (H ▹ p)) ((H ▹ p) ◆ (S ▹ f))⟩]

theorem scopes_ok : Certified scopes := by
  unfold scopes
  iterate 3 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  all_goals intro σ i; simp only [two,Claim.True,value_app,value_comp,hull_exact]
  · exact solve (restrict i).subst _
  · exact post (restrict i).subst _
  exact lift (restrict i).subst _

end Fusion

end Hstar.Observation.Completion.Reflection.Work
