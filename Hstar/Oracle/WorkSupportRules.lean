module

public import Hstar.Oracle.WorkSupportGround
import Hstar.Oracle.WorkMask
public import Hstar.Oracle.WorkZero
import Hstar.Oracle.WorkSupportSquare

/-! # Shortcut signed tests on masks and bypass logical intermediates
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
local notation "A" => detector

theorem first_iff (f : Term) :
    (Claim.eq (M ▹ f) TOP).True ↔ (Claim.no .strict f).True := by
  change v(M ▹ f) = v(TOP) ↔ ¬ app v(f) v(BOT) = v(BOT)
  rw [value_app,run,Merge.value_top,DataTerms.value_bot,high]

theorem twice_iff (f : Term) :
    (Claim.eq (M ▹ (M ▹ f)) TOP).True ↔ (Claim.nle f BOT).True := by
  change v(M ▹ (M ▹ f)) = v(TOP) ↔ ¬ v(f) ≤ v(BOT)
  rw [value_app,value_app,run,run,Merge.value_top,DataTerms.value_bot,twice]
  exact not_congr ⟨Eq.le,fun h => le_antisymm h (embed_bot_le _)⟩

def signs := unary (fun f => .eq (M ▹ f) TOP) (fun f => .no .strict f) ++
  unary (fun f => .eq (M ▹ (M ▹ f)) TOP) (fun f => .nle f BOT)

theorem signs_ok : Certified signs :=
  (certify_unary first_iff).append (certify_unary twice_iff)

def compare := both (fun f g => .le (M ▹ g) (M ▹ f)) (fun f g => .le g (D ◆ f)) ++
  both (fun f g => .nle (M ▹ g) (M ▹ f)) (fun f g => .nle g (D ◆ f))

theorem compare_ok : Certified Support.compare := by
  apply Certified.append
  · exact certify_both Fusion.mask_order
  exact certify_both fun f g => not_congr (Fusion.mask_order f g)

def localLaws : Bundle :=
  [one fun f => ⟨[],.eq (A ▹ f) (D ◆ f)⟩,
   one fun f => ⟨[],.eq (Y ▹ (D ◆ f)) (D ▹ (Y ▹ f))⟩,
   one fun f => ⟨[],.eq (V ▹ (D ◆ f)) (Term.join I (D ◆ f))⟩,
   one fun f => ⟨[],.eq (D ◆ (V ▹ f)) (Term.join D (D ◆ f))⟩,
   one fun f => ⟨[],.eq (D ◆ (L ▹ f)) (D ◆ f)⟩,
   one fun f => ⟨[],.eq (D ◆ (R ▹ f)) (D ◆ f)⟩,
   two fun f g => ⟨[.le f g,.le g (R ▹ f)],.eq (D ◆ g) (D ◆ f)⟩]

theorem local_ok : Certified localLaws := by
  unfold localLaws
  iterate 7 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  all_goals
    intro σ h
    simp only [one,two,Claim.True,List.Forall,value_app,value_comp,join_value,
      show v(Y) = yc from rfl,show v(V) = vc from rfl,show v(D) = dv from rfl,
      show v(I) = ic from rfl,Saturate.l_apply,Saturate.r_apply] at h ⊢
  · exact act _
  · exact fixed _
  · exact complete _
  · exact closure _
  · exact interval (Saturate.lower _) (Saturate.middle _)
  · exact interval ((Saturate.lower _).trans (Saturate.middle _)) le_rfl
  exact interval h.1 h.2

end Support

end Hstar.Observation.Completion.Reflection.Work
