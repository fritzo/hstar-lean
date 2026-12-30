module

public import Hstar.Oracle.MergePromotion
import Hstar.Oracle.MergeSwitch
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.KernelOrder

/-! # Finite observers witness disequality between completed programs
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Signed.Native
open Shallow.Basis (concrete hd_pair tl_pair)
open Formal (first second pointwise push)
open DataTerms (value value_app value_comp value_bot)
open Merge (value_first value_second value_top pair_at point_at)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => Completion.embed (⊥ : Behavior)
local notation "TOP" => Completion.embed (Top.top : Behavior)
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
variable {M : Completion → Prop}

/-- A negative observation on arbitrary completed programs has a finite separator. -/
theorem finite_separator {x y : Completion} (h : ¬ x ≤ y) :
    ∃ p : Behavior, app (Completion.embed p) x = TOP ∧ app (Completion.embed p) y = BOT := by
  obtain ⟨p,hx,hy⟩ := (separated_iff x y).mpr h
  have a : ∃ b : Below p, app (Completion.embed b.val) x ≠ BOT := by
    by_contra! q
    rw [← iSup_embed_below p,iSup_app_left] at hx
    have t := hx.ge.trans (iSup_le fun b => (q b).le)
    exact Behavior.bot_ne_top (embedding.injective (le_antisymm (embed_bot_le _) t))
  obtain ⟨b,j⟩ := a
  have k := le_antisymm ((app_mono b.property (le_refl y)).trans_eq hy) (embed_bot_le _)
  refine ⟨Behavior.app (Behavior.app (Algebra.denote Term.b) Behavior.div) b.val,?_⟩
  rw [← app_embed,← app_embed]
  change app (comp _ _) x = TOP ∧ app (comp _ _) y = BOT
  rw [comp_apply,comp_apply,k,app_embed,Behavior.div_bot,Kernel.nonzero j]
  exact ⟨rfl,rfl⟩

theorem promote_witness (m : ClosedPrograms M) (x : Completion) :
    (∃ p, M p ∧ Holds 0 (app (app (value Merge.promoteBase) x) p)) ↔ ¬ Holds 0 x := by
  constructor
  · rintro ⟨p,_,h⟩ k
    exact (holds_step _ _).mp ((Merge.promoteBase_at x).mpr k) p h
  intro h
  let u := pair (app hd x) (app tl x)
  let v := pair (app tl x) (app hd x)
  obtain ⟨p,i,j⟩ := finite_separator (x := u) (y := v)
    (by rwa [Shallow.pair_le_iff,← le_antisymm_iff])
  refine ⟨Completion.embed p,m.finite p,?_⟩
  rw [Merge.promoteBase,Merge.curry_at,Holds]
  simp only [pair_at,point_at,value_comp,comp_apply,value_first,value_second,
      hd_pair,tl_pair,value_app,value_top,value_bot]
  change pair _ _ = app (app (value .k) (pair TOP BOT)) _
  rw [show value .k = Completion.embed (Algebra.denote Term.k) from rfl,k_apply,
    Cut.OpenModel.pair_eq]
  exact ⟨i,j⟩

end Signed.Native

end Hstar.Observation.Completion.Reflection.Work
