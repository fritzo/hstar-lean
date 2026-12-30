module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.FlatRepack
public import Hstar.Oracle.FlatForm
import Hstar.Oracle.HornFamilies
import Hstar.Oracle.UniqueFix

/-! # The outer shape of a formed predicate is uniform over all environments
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
open Flat
namespace Outer
local notation "K" => Term.k
local notation "Y" => Term.leastFixedPoint
local notation "bot" => Completion.embed (⊥ : Behavior)
local notation "top" => Completion.embed (Top.top : Behavior)
local notation "kc" => Completion.embed (Algebra.denote K)
local notation "yc" => Completion.embed (Algebra.denote Y)

open Cut.Sections (const_ne_pair const_inj)

theorem proper {a : Completion} {P : Prop} (i : Decodes a P) : a ≠ top := by
  have k : top = app kc top := by
    apply ext_app
    intro x
    rw [top_apply,k_apply]
  induction i with
  | atom => exact fun e => const_ne_pair _ _ _ (k.symm.trans (const_inj (e.trans k)).symm)
  | meet => exact fun e => const_ne_pair _ _ _ (k.symm.trans e.symm)
  | reject _ h =>
    intro e
    have r := const_inj ((const_inj (e.trans k)).trans k)
    exact h top (by rw [r,top_apply])

def Paired (p : Completion) := ∀ e, ∃ x y, app p e = pair x y
def Constant (p : Completion) := ∀ e, ∃ x, app p e = app kc x

theorem split {a : Completion} {P : Prop} (d : Decodes a P) :
    (∃ x y, a = pair x y) ∨ (∃ x, a = app kc x) := by
  cases d with
  | atom | reject => exact Or.inr ⟨_,rfl⟩
  | meet => exact Or.inl ⟨_,_,rfl⟩

theorem uniform {p : Completion} (h : Form p) : Paired p ∨ Constant p := by
  obtain ⟨_,d⟩ := h bot
  rcases split d with ⟨x,y,i⟩ | ⟨u,i⟩
  · left
    intro e
    obtain ⟨_,k⟩ := h e
    refine (split k).resolve_right ?_
    rintro ⟨z,j⟩
    have v := app_mono (app_mono (le_refl p) (embed_bot_le e)) (le_refl top)
    rw [i,j,Horn.pair_at,top_apply,top_apply,k_apply] at v
    apply proper k
    apply ext_app
    intro t
    rw [j,k_apply,top_apply]
    exact le_antisymm (le_embed_top _) v
  right
  intro e
  obtain ⟨_,k⟩ := h e
  refine (split k).resolve_left ?_
  rintro ⟨x,y,j⟩
  have v := app_mono (app_mono (le_refl p) (embed_bot_le e)) (le_refl bot)
  rw [i,j,Horn.pair_at,bot_apply,bot_apply,k_apply] at v
  apply d.ne_bot
  apply ext_app
  intro t
  rw [i,k_apply,bot_apply]
  exact le_antisymm v (embed_bot_le _)

theorem paired_iff {p : Completion} (h : Form p) (e : Completion) :
    Paired p ↔ app (app p e) bot = bot := by
  constructor
  · intro d
    obtain ⟨a,b,i⟩ := d e
    rw [i,Horn.pair_at,bot_apply,bot_apply]
  intro i
  refine (uniform h).resolve_right ?_
  intro j
  obtain ⟨x,k⟩ := j e
  obtain ⟨_,d⟩ := h e
  apply d.ne_bot
  rw [k,k_apply] at i
  apply ext_app
  intro y
  rw [k,k_apply,bot_apply,i]

theorem solved {p : Completion} (h : Form p) (e : Completion) :
    app yc (app p e) = app (app p e) bot := by
  obtain ⟨_,d⟩ := h e
  rcases split d with ⟨x,y,i⟩ | ⟨u,i⟩
  · have r : app (app p e) bot = bot := by rw [i,Horn.pair_at,bot_apply,bot_apply]
    rw [r]
    exact le_antisymm (Y_le r.le) (embed_bot_le _)
  rw [UniqueFix.unfold (app p e),i,k_apply,k_apply]

end Outer

end Hstar.Observation.Completion.Reflection.Work
