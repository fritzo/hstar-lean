module

public import Hstar.Oracle.WorkFusionKeys
public import Hstar.Oracle.WorkSpelling
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedClosure
public import Hstar.Oracle.WorkSupportMask
public import Hstar.Oracle.WorkTransitiveTerms
import Hstar.Oracle.WorkSupportSquare

/-! # Closed equations for support, mask iteration and the two recursion closures
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
open Flat
open DataTerms (value value_app value_comp)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "Y" => Term.leastFixedPoint
local notation "v(" x ")" => value x
local notation "V" => Term.closure
local notation "D" => Term.div
namespace Support
local notation "bot" => Completion.embed (⊥ : Behavior)
local notation "top" => Completion.embed (Top.top : Behavior)
local notation "dv" => Completion.embed Behavior.div
local notation "vc" => Completion.embed (Algebra.denote V)
local notation "yc" => Completion.embed (Algebra.denote Y)
local notation "ic" => Completion.embed (Algebra.denote I)
local notation "jc" => Completion.embed (Algebra.denote Term.j)
local notation "J" => Term.j
local notation "L" => Saturate.l
local notation "R" => Saturate.r
local notation "M" => Fusion.maskTerm
def detector := Term.b ▹ D
local notation "A" => detector

theorem act (f : Completion) : app v(A) f = detect f := by
  rw [detector,value_app]
  rfl

theorem run (f : Completion) : app v(M) f = mask f := by
  rw [Fusion.maskTerm,value_comp,comp_apply]
  change app jc (app v(A) f) = mask f
  rw [act]
  rfl

theorem isClosure : app vc v(A) = v(A) := by
  apply closure_of_extensive
  · intro x
    rw [act]
    exact extensive _
  intro x
  rw [act,act,idem]

def recursion : Bundle :=
  [ground ⟨[],closed A⟩,
   ground ⟨[],.eq (Y ◆ A) (D ◆ Y)⟩,
   ground ⟨[],.eq (A ◆ L) A⟩,ground ⟨[],.eq (A ◆ R) A⟩,
   ground ⟨[],.eq (V ◆ A) ((J ▹ I) ◆ A)⟩,
   ground ⟨[],.eq (A ◆ V) ((J ▹ D) ◆ A)⟩,
   ground ⟨[],.eq (A ◆ J) ((J ▹ D) ◆ D)⟩]

theorem recursion_ok : Certified recursion := by
  unfold recursion
  iterate 7 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  · exact fun _ _ => isClosure
  all_goals
    intro σ _
    simp only [ground,Claim.True,value_comp,value_app,show v(Y) = yc from rfl,
      show v(V) = vc from rfl,show v(J) = jc from rfl,show v(I) = ic from rfl,
      show v(D) = dv from rfl]
    apply ext_app
    intro f
    simp only [comp_apply,act,Saturate.l_apply,Saturate.r_apply,j_apply]
  · exact fixed f
  · exact interval (Saturate.lower f) (Saturate.middle f)
  · exact interval ((Saturate.lower f).trans (Saturate.middle f)) le_rfl
  · exact complete f
  · exact closure f
  exact detect_join f

def iteration : Bundle :=
  [ground ⟨[],.eq (Y ◆ M) A⟩,ground ⟨[],.eq (A ◆ M) (A ◆ J)⟩,
   ground ⟨[],.eq (M ◆ M) ((K ▹ (J ▹ D)).join D)⟩,
   ground ⟨[],.eq (M ◆ M ◆ M) TOP⟩,ground ⟨[],.eq (Y ▹ M) TOP⟩]

theorem iteration_ok : Certified iteration := by
  unfold iteration
  iterate 5 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  all_goals
    intro σ _
    simp only [ground,Claim.True,value_comp,join_value,value_app,Merge.value_top,
      show v(Y) = yc from rfl,show v(J) = jc from rfl,show v(D) = dv from rfl,
      show v(K) = Completion.embed (Algebra.denote K) from rfl]
  · apply ext_app
    intro f
    rw [comp_apply,run,act,least]
  · apply ext_app
    intro f
    rw [comp_apply,comp_apply,run,act,act,detect_mask,detect_join]
  · apply ext_app
    intro f
    rw [comp_apply,run,run,square,sup_app,k_apply]
  · apply ext_app
    intro f
    rw [comp_apply,comp_apply,run,run,run,cube,top_apply]
  exact y_mask _ run

end Support

end Hstar.Observation.Completion.Reflection.Work
