module

public import Hstar.Oracle.FiniteConversion
import Hstar.Oracle.KernelOrder
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # A disjunction of equations as one solvability test

Two arbitrary programs serve as masks. The equation p (DIV q) = BOT
forces at least one mask to be empty, and allows either choice.
No recognition of a datatype is needed.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Merge
open Shallow.Basis (concrete push_at hd_pair tl_pair)
open DataTerms
open Formal (first second pointwise push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "DIV" => embed Behavior.div
local notation "I" => embed (Algebra.denote Term.identity)

theorem value_first : value first = hd := by rw [Formal.first,value_app,value_app]; rfl
theorem value_second : value second = tl := by
  rw [Formal.second,value_app,value_app,value_app]
  rfl
theorem value_top : value .top = TOP := by rw [value,Behavior.denote_top]
theorem value_div : value .div = DIV := rfl
theorem value_curry : value curry = Horn.curryConsumer := by
  rw [curry,value_app,value_app,value_comp]
  rfl

theorem point_at (f g : Term) (x : Completion) :
    app (value (pointwise f g)) x = app (app (value f) x) (app (value g) x) := by
  rw [pointwise,value_app,value_app]
  exact subs_apply _ _ _

theorem pair_at (f g : Term) (x : Completion) :
    app (value (push f g)) x = pair (app (value f) x) (app (value g) x) := by
  rw [push,point_at,value_comp,comp_apply]
  rfl

theorem curry_at (f : Term) (x y : Completion) :
    app (app (value (curry ▹ f)) x) y = app (value f) (pair x y) := by
  rw [value_app,value_curry,Horn.curry_at]

theorem switch {p q : Completion} (h : app p (app DIV q) = BOT) : p = BOT ∨ q = BOT := by
  by_cases e : q = BOT
  · exact Or.inr e
  rw [Kernel.nonzero e] at h
  exact Or.inl (le_antisymm (bot_of_top h.le) (embed_bot_le _))

def mask (p f : Term) := pointwise (Term.j ◆ Term.div ◆ p) f

theorem mask_at (p f : Term) (x : Completion) :
    app (value (mask p f)) x = app DIV (app (value p) x) ⊔ app (value f) x := by
  rw [mask,point_at,value_comp,comp_apply,value_comp,comp_apply,value_div]
  exact j_apply _ _

theorem mask_iff (p u : Completion) :
    Holds 0 (app DIV p ⊔ u) ↔ (p = BOT → Holds 0 u) := by
  by_cases e : p = BOT
  · rw [e,app_embed,Behavior.div_bot,sup_eq_right.mpr (embed_bot_le _)]
    simp
  rw [Kernel.nonzero e,sup_eq_left.mpr (le_embed_top _)]
  have f : app hd TOP = TOP := le_antisymm (le_embed_top _)
    ((hd_pair TOP TOP).ge.trans (app_mono le_rfl (le_embed_top _)))
  have g : app tl TOP = TOP := le_antisymm (le_embed_top _)
    ((tl_pair TOP TOP).ge.trans (app_mono le_rfl (le_embed_top _)))
  simp [Holds,e,f,g]

theorem either (u v : Completion) :
    (∃ p q, app p (app DIV q) = BOT ∧ Holds 0 (app DIV p ⊔ u) ∧
      Holds 0 (app DIV q ⊔ v)) ↔ Holds 0 u ∨ Holds 0 v := by
  simp only [mask_iff]
  constructor
  · rintro ⟨p,q,h,l,r⟩
    exact (switch h).imp l r
  have t : TOP ≠ BOT := fun e => Behavior.bot_ne_top (embedding.injective e.symm)
  rintro (l|r)
  · exact ⟨BOT,TOP,bot_apply _,fun _ => l,fun e => (t e).elim⟩
  have i : I ≠ BOT := fun e => t (by rw [← identity_apply TOP,e,bot_apply])
  exact ⟨I,BOT,by rw [app_embed,Behavior.div_bot,identity_apply],fun e => (i e).elim,fun _ => r⟩

end Hstar.Observation.Completion.Reflection.Merge
