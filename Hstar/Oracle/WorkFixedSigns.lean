module

public import Hstar.Oracle.WorkFixedPort
import Hstar.Oracle.UniqueLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.WorkTransitiveTerms
public import Hstar.Oracle.WorkZero

/-! # Counterexamples to uniqueness and transport through recursion closures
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
namespace Port
variable (u : Port)
local notation "U" => u.test
local notation "N" => u.reject
local notation "L" => Saturate.l
local notation "R" => Saturate.r

def comparison : Bundle :=
  [two fun f x => ⟨[.le x (f ▹ x),.nle x (Y ▹ f)],N f⟩,
   one fun f => ⟨[strict f,.nle f BOT],N f⟩,
   one fun f => ⟨[N f],.nle TOP (Y ▹ f)⟩,
   one fun f => ⟨[.le I f,.nle TOP (Y ▹ f)],N f⟩,
   one fun f => ⟨[.le (f ▹ TOP) (Y ▹ f)],U f⟩,
   one fun f => ⟨[U f,.le f (f ◆ f)],.le (f ▹ TOP) (Y ▹ f)⟩]

theorem comparison_ok : Certified u.comparison := by
  unfold comparison
  iterate 6 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  all_goals intro σ i; simp only [one,two,List.Forall,u.pos,u.neg] at i ⊢
  all_goals simp only [Claim.True,strict,Tag.read,value_app,value_comp,
    DataTerms.value_bot,Merge.value_top] at i ⊢
  · exact fun h => i.2 (h.upper i.1)
  · exact fun h => i.2 (UniqueFix.strict h i.1).le
  · exact fun t => i (UniqueFix.iff_upper.mpr fun _ _ => (le_embed_top _).trans t)
  · exact fun h => i.2 ((expansive i.1).mp h).ge
  · exact UniqueFix.iff_upper.mpr fun _ h => h.trans
      ((app_mono le_rfl (le_embed_top _)).trans i)
  exact (top_iff i.2).mp i.1

def viaClosure : Bundle :=
  unary (fun f => U (V ▹ f)) (fun f => .eq (Y ▹ f) TOP) ++
  unary (fun f => N (V ▹ f)) (fun f => .nle TOP (Y ▹ f)) ++
  unary (fun f => U (L ▹ f)) U ++ unary (fun f => U (R ▹ f)) U

theorem via_ok : Certified u.viaClosure := by
  repeat' apply Certified.append
  all_goals apply certify_unary; intro f
  · rw [u.pos,Claim.True,value_app,value_app,Merge.value_top]
    exact closed_iff _
  · rw [u.neg,Claim.True,value_app,value_app,Merge.value_top]
    exact not_congr ((closed_iff _).trans
      ⟨fun e => e.ge,fun t => le_antisymm (le_embed_top _) t⟩)
  · rw [u.pos,u.pos,value_app,Saturate.l_apply]
    exact (Saturate.same (Saturate.lower _) (Saturate.middle _)).2.2
  rw [u.pos,u.pos,value_app,Saturate.r_apply]
  exact (Saturate.same ((Saturate.lower _).trans (Saturate.middle _)) le_rfl).2.2

def bridge := unary U solve ++ unary U bound ++
  unary N (fun f => bad (atom f I) (atom I (K ▹ (Y ▹ f))))

theorem bridge_ok : Certified u.bridge :=
  ((certify_unary fun f => (u.pos f).trans (solve_iff f).symm).append
    (certify_unary fun f => (u.pos f).trans (bound_iff f).symm)).append
      (certify_unary fun f => (u.neg f).trans (logical.neg f).symm)

end Port
end Fixed

end Hstar.Observation.Completion.Reflection.Work
