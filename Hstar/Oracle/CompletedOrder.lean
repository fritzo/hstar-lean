module

public import Hstar.A.CompletedPairs
public import Hstar.FixedPointUniqueness
import Hstar.CombinatorEquations
import Hstar.Oracle.CompletedLimits
import Mathlib.Data.Finset.Attr
import Mathlib.Data.List.Induction
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Tactic.SetLike

/-! # Pointwise order and uniform fixed points on completed values -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "S" => embed (Algebra.denote Term.s)
local notation "C" => embed (Algebra.denote Term.c)
local notation "W" => embed (Algebra.denote Term.w)

theorem le_embed_top (x : Completion) : x ≤ TOP := by
  exact (iSup_embed_below x).ge.trans (iSup_le fun _ => (embed_le_iff _ _).mpr _root_.le_top)

theorem bot_apply (x : Completion) : app BOT x = BOT := by
  approximate_completion
  exact Behavior.bot_apply _

theorem top_apply (x : Completion) : app TOP x = TOP := by
  approximate_completion
  exact Behavior.top_apply _

theorem identity_apply (x : Completion) : app I x = x := by
  approximate_completion
  exact Behavior.identity_apply _

theorem comp_apply (f g x : Completion) : app (comp f g) x = app f (app g x) := by
  approximate_completion
  exact Behavior.comp_apply _ _ _

theorem tran_apply (f g x : Completion) : app (app (app C f) g) x = app (app f x) g := by
  approximate_completion
  exact Behavior.tran_apply _ _ _

theorem k_apply (x y : Completion) : app (app (embed (Algebra.denote .k)) x) y = x := by
  approximate_completion
  exact Behavior.k_apply _ _

theorem j_apply (x y : Completion) : app (app (embed (Algebra.denote .j)) x) y = x ⊔ y := by
  approximate_completion
  exact Behavior.j_apply _ _

theorem subs_apply (f g x : Completion) : app (app (app S f) g) x = app (app f x) (app g x) := by
  approximate_completion
  exact Behavior.subs_apply _ _ _

theorem copy_apply (f x : Completion) : app (app W f) x = app (app f x) x := by
  approximate_completion
  exact Behavior.copy_apply _ _

theorem sup_app (f g x : Completion) : app (f ⊔ g) x = app f x ⊔ app g x := by
  approximate_completion
  exact Behavior.sup_app _ _ _

theorem comp_mono {f g x y : Completion} (hf : f ≤ g) (hx : x ≤ y) : comp f x ≤ comp g y :=
  app_mono (app_mono le_rfl hf) hx

theorem Y_le {f x : Completion} (h : app f x ≤ x) : app Y f ≤ x := by
  rw [app_right]
  refine iSup_le fun b => ?_
  rw [Behavior.leastFixedPoint_apply, embed_fixed_le_iff]
  intro n
  induction n with
  | zero => exact embed_bot_le _
  | succ _ ih => exact (embed_app_le b.property ih).trans h

theorem eq_Y {y : Completion} (h : y = app (app S I) y) : y = Y := by
  have fix (f : Completion) : app y f = app f (app y f) := by
    simpa only [subs_apply, identity_apply] using congrArg (app · f) h
  refine le_antisymm ?_ (le_of_app_le fun f => Y_le (fix f).ge)
  refine (iSup_embed_below y).ge.trans (iSup_le fun b => (embed_le_iff _ _).mpr ?_)
  apply Behavior.le_leastFixedPoint_of_unfoldFromTop
  intro n f
  have bound : app y (embed f) ≤ embed (Behavior.unfoldFromTop f n) := by
    induction n with
    | zero => exact le_embed_top _
    | succ n ih =>
      rw [Behavior.unfoldFromTop, ← app_embed]
      exact (fix _).trans_le (app_mono le_rfl ih)
  exact (embed_le_iff _ _).mp ((embed_app_le b.property le_rfl).trans bound)

theorem top_of_bot {f : Completion} (h : TOP ≤ app f BOT) : TOP ≤ f := by
  apply le_of_app_le
  intro x
  rw [top_apply]
  exact h.trans (app_mono le_rfl (embed_bot_le _))

theorem bot_of_top {f : Completion} (h : app f TOP ≤ BOT) : f ≤ BOT := by
  apply le_of_app_le
  intro x
  rw [bot_apply]
  exact (app_mono le_rfl (le_embed_top _)).trans h

private theorem nil_of_ne_bot {x : Completion} (h : ¬ x ≤ BOT) : [] ∈ x.carrier := by
  by_contra hn
  apply h
  intro args ha
  obtain ⟨b, hb, hx⟩ := x.covered ha
  apply False.elim
  apply hn
  apply hx
  induction b using Quotient.inductionOn with | h t
  exact (Observation.probe_nil t).mpr (Observation.Probe.converges hb)

theorem double_bot {x : Completion} (h : x ≤ app (app x BOT) BOT) : x = TOP ∨ x ≤ BOT := by
  by_cases hb : x ≤ BOT
  · exact Or.inr hb
  left
  have hx : ¬ app x BOT ≤ BOT := by
    intro he
    apply hb
    exact h.trans ((app_mono he le_rfl).trans_eq (bot_apply _))
  have one {v : Completion} (c : Code) (ts : List Code)
      (ha : ts ∈ (app v BOT).carrier) : c :: ts ∈ v.carrier := by
    have he := app_mono (le_refl v) (embed_bot_le (embed (Behavior.ofCode c))) ha
    rw [app_left, mem_iSup] at he
    obtain ⟨b, h'⟩ := he
    exact b.property ((Behavior.mem_traces_app _ _ _).mp h')
  refine le_antisymm (le_embed_top _) ?_
  suffices all : ∀ args, args ∈ x.carrier from fun args _ => all args
  intro args
  induction args using List.twoStepInduction with
  | nil => exact nil_of_ne_bot hb
  | singleton a => exact one a [] (nil_of_ne_bot hx)
  | cons_cons a b l ih => exact one a _ (one b _ (h ih))

theorem top_le_of_top_le_comp (f g : Completion)
    (h : TOP ≤ comp f g) (hg : app g BOT ≤ BOT) : TOP ≤ f := by
  apply top_of_bot
  have hh := app_mono h (le_refl (BOT : Completion))
  rw [top_apply, comp_apply] at hh
  exact hh.trans (app_mono le_rfl hg)

theorem le_bot_of_comp_le_bot (f g : Completion)
    (h : comp f g ≤ BOT) (hg : TOP ≤ app g TOP) : f ≤ BOT := by
  apply bot_of_top
  have hh := app_mono h (le_refl (TOP : Completion))
  rw [bot_apply, comp_apply] at hh
  exact (app_mono le_rfl hg).trans hh

theorem top_le_of_top_le_subs (f g : Completion)
    (h : TOP ≤ app (app S f) g) (hg : app g BOT ≤ BOT) : TOP ≤ f := by
  apply top_of_bot
  apply top_of_bot
  have hh := app_mono h (le_refl (BOT : Completion))
  rw [top_apply, subs_apply] at hh
  exact hh.trans (app_mono le_rfl hg)

theorem le_bot_of_subs_le_bot (f g : Completion)
    (h : app (app S f) g ≤ BOT) (hg : TOP ≤ app g TOP) : f ≤ BOT := by
  apply bot_of_top
  apply bot_of_top
  have hh := app_mono h (le_refl (TOP : Completion))
  rw [bot_apply, subs_apply] at hh
  exact (app_mono le_rfl hg).trans hh

theorem top_le_of_top_le_tran_bot (f : Completion)
    (h : TOP ≤ app (app C f) BOT) : TOP ≤ f := by
  apply top_of_bot
  apply top_of_bot
  have hh := app_mono h (le_refl (BOT : Completion))
  simpa only [top_apply, tran_apply] using hh

theorem le_bot_of_tran_top_le_bot (f : Completion)
    (h : app (app C f) TOP ≤ BOT) : f ≤ BOT := by
  apply bot_of_top
  apply bot_of_top
  have hh := app_mono h (le_refl (TOP : Completion))
  simpa only [bot_apply, tran_apply] using hh

theorem top_le_of_top_le_w (f : Completion)
    (h : TOP ≤ app W f) : TOP ≤ f := by
  apply top_of_bot
  apply top_of_bot
  have hh := app_mono h (le_refl (BOT : Completion))
  simpa only [top_apply, copy_apply] using hh

theorem le_bot_of_w_le_bot (f : Completion)
    (h : app W f ≤ BOT) : f ≤ BOT := by
  apply bot_of_top
  apply bot_of_top
  have hh := app_mono h (le_refl (TOP : Completion))
  simpa only [bot_apply, copy_apply] using hh

end Hstar.Observation.Completion
