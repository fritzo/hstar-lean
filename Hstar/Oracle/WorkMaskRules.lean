module

public import Hstar.Oracle.WorkFixedNative
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.ComplementMask
public import Hstar.Oracle.WorkFusionKeys
import Hstar.Oracle.WorkMask

/-! # Logical and signed exchanges for masks with native unary predicates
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
open Reflection.Complement (div_zero div_top)
local notation "M" => mask
local notation "bot" => Completion.embed (⊥ : Behavior)
local notation "top" => Completion.embed (Top.top : Behavior)
local notation "dv" => Completion.embed Behavior.div
local notation "vc" => Completion.embed (Algebra.denote Term.closure)
local notation "yc" => Completion.embed (Algebra.denote Term.leastFixedPoint)

theorem guard (x y : Term) : (seq (zero x) (zero y)).True ↔ v(M y) ≤ v(M x) :=
  (zero_iff x y).trans (mask_order x y).symm

theorem mask_unique (x : Term) : UniqueFix v(M x) ↔ ¬ (strict x).True := by
  have e := Fixed.closed_iff v(M x)
  rw [closed_mask,least_mask] at e
  rw [e,value_comp]
  change comp dv v(x) = top ↔ ¬ app v(x) v(BOT) = v(BOT)
  rw [DataTerms.value_bot]
  constructor
  · intro h
    apply (div_top _).mp
    rw [← comp_apply,h,top_apply]
  intro n
  apply le_antisymm (le_embed_top _)
  apply top_of_bot
  rw [comp_apply,(div_top _).mpr n]

theorem mask_strict (x : Term) : (strict (M x)).True ↔ v(x) = v(BOT) := by
  change app v(M x) v(BOT) = v(BOT) ↔ _
  rw [DataTerms.value_bot,bottom_mask,value_comp,show v(D) = dv from rfl]
  constructor
  · intro h
    apply ext_app
    intro z
    rw [bot_apply]
    by_contra n
    have k := (div_top _).mpr n
    rw [← comp_apply,h,bot_apply] at k
    exact Complement.apart k
  intro h
  rw [h]
  apply ext_app
  intro z
  rw [comp_apply,bot_apply,div_zero]

def maskLaws : Bundle :=
  [one fun f => ⟨[],closed (M f)⟩,
   one fun f => ⟨[],.eq (Y ▹ M f) (D ◆ f)⟩,
   one fun f => ⟨[],.eq (M f ▹ BOT) (D ◆ f)⟩,
   two fun f g => ⟨[],.eq (M (f.join g)) (M f ◆ M g)⟩,
   two fun f g => ⟨[],.eq (M f ▹ g) ((D ◆ f).join g)⟩]

theorem maskLaws_ok : Certified maskLaws := by
  unfold maskLaws
  iterate 5 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  · exact fun σ _ => closed_mask _
  · intro σ _
    change v(Y ▹ M (σ 0)) = _
    rw [value_app]
    exact least_mask _
  · intro σ _
    change v(M (σ 0) ▹ BOT) = _
    rw [value_app,DataTerms.value_bot]
    exact bottom_mask _
  · intro σ _
    change v(M ((σ 0).join (σ 1))) = v(M (σ 0) ◆ M (σ 1))
    rw [value_comp,mask_join]
  intro σ _
  change v(M (σ 0) ▹ σ 1) = v((D ◆ σ 0).join (σ 1))
  rw [value_app,join_value,act]

def maskPositive := both (fun x y => seq (zero x) (zero y)) (fun x y => .le (M y) (M x))
def maskNegative := both (fun x y => bad (zero x) (zero y)) (fun x y => .nle (M y) (M x))
def maskStrict := unary (fun x => strict (M x)) (fun x => .eq x BOT)
def maskUnique := unary (fun x => Fixed.native.test (M x)) (fun x => .no .strict x) ++
  unary (fun x => Fixed.native.reject (M x)) strict

theorem maskPositive_ok : Certified maskPositive := certify_both guard
theorem maskNegative_ok : Certified maskNegative := certify_both fun x y => not_congr (guard x y)
theorem maskStrict_ok : Certified maskStrict := certify_unary mask_strict
theorem maskUnique_ok : Certified maskUnique := by
    apply Certified.append <;> apply certify_unary
    · exact mask_unique
    exact fun x => (not_congr (mask_unique x)).trans not_not

end Fusion

end Hstar.Observation.Completion.Reflection.Work
