module

public import Hstar.Oracle.ProjectionAlgebra
import Hstar.Oracle.KernelOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Pair.JoinObstruction
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder

/-! # The exact law for joining representatives

Normalization respects the equivalence relation on representatives
under binary join just when arguments may be normalized before joining
and normalizing the result. Closure operators satisfy the law. Even a
two-valued idempotent can violate it and break the commutation rule.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "DIV" => embed Behavior.div
local notation "K" => embed (Algebra.denote Term.k)

def JoinCompatible (P : Projection) :=
  ∀ x y, app P.pr (app P.pr x ⊔ app P.pr y) = app P.pr (x ⊔ y)

theorem compatible_iff (P : Projection) :
    P.JoinCompatible ↔ ∀ x y a b, app P.pr x = app P.pr a → app P.pr y = app P.pr b →
      app P.pr (x ⊔ y) = app P.pr (a ⊔ b) := by
  constructor
  · intro h x y a b hx hy
    rw [← h x y, hx, hy, h]
  intro h x y
  exact h _ _ _ _ (P.idem x) (P.idem y)

theorem compatible_of_extensive (P : Projection) (h : ∀ x, x ≤ app P.pr x) : P.JoinCompatible := by
  intro x y
  apply le_antisymm
  · have u : app P.pr x ⊔ app P.pr y ≤ app P.pr (x ⊔ y) :=
      sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right)
    exact (app_mono le_rfl u).trans_eq (P.idem _)
  exact app_mono le_rfl (sup_le_sup (h x) (h y))

theorem closure_compatible (a : Completion) : (ofClosure a).JoinCompatible :=
  compatible_of_extensive _ (le_closure a)

theorem JoinCompatible.norm_join {P : Projection} (h : P.JoinCompatible)
    (Q : Projection) (f g : Completion) :
    P.norm Q (P.norm Q f ⊔ P.norm Q g) = P.norm Q (f ⊔ g) := by
  apply ext_app
  intro x
  rw [norm_at, sup_app, norm_right, norm_right, norm_at, norm_at, h, norm_at, sup_app]

private def test := comp DIV (embed Behavior.selfApply)

private theorem off : app test BOT = BOT := by
  rw [test, comp_apply, app_embed, Behavior.selfApply_apply, Behavior.bot_apply,
    app_embed, Behavior.div_bot]

private theorem on : app test TOP = TOP := by
  rw [test, comp_apply, app_embed, Behavior.selfApply_apply]
  apply Kernel.nonzero
  rw [← app_embed, top_apply]
  exact fun e => Behavior.bot_ne_top (embedding.injective e.symm)

private theorem binary (p : Completion) : app test p = BOT ∨ app test p = TOP := by
  rw [test,comp_apply]
  by_cases h : app (embed Behavior.selfApply) p = BOT
  · left
    rw [h, app_embed, Behavior.div_bot]
  exact Or.inr (Kernel.nonzero h)

private def diagonal : Projection :=
  ⟨test,fun x => by
    rcases binary x with h|h
    · rw [h,off]
    rw [h,on]⟩

private theorem probes :
    ∃ x y, app diagonal.pr x = BOT ∧ app diagonal.pr y = BOT ∧ app diagonal.pr (x ⊔ y) = TOP := by
  refine ⟨embed Behavior.crossProbeLeft,embed Behavior.crossProbeRight,?_,?_,?_⟩
  · rw [diagonal]; dsimp only
    rw [test,comp_apply,app_embed,Behavior.selfApply_apply,Behavior.crossProbeLeft_self,
      app_embed,Behavior.div_bot]
  · rw [diagonal]; dsimp only
    rw [test,comp_apply,app_embed,Behavior.selfApply_apply,Behavior.crossProbeRight_self,
      app_embed,Behavior.div_bot]
  change app test _ = _
  rw [test,comp_apply,← embed_sup,app_embed]
  exact Kernel.nonzero fun h => Behavior.selfApply_join_ne_bot (embedding.injective h)

theorem commuting_counterexample :
    ∃ P : Projection, (∀ x, app P.pr x = BOT ∨ app P.pr x = TOP) ∧ ¬ P.JoinCompatible ∧
      ∃ f g, P.Total f ∧ P.Total g ∧ P.norm P f = P.norm P g ∧
        P.norm P (P.through g f) = P.norm P (P.through f g) ∧ ¬ P.Total (f ⊔ g) := by
  obtain ⟨x,y,hx,hy,hxy⟩ := probes
  have ne : TOP ≠ BOT := fun h => Behavior.bot_ne_top (embedding.injective h.symm)
  refine ⟨diagonal,binary,?_,app K x,app K y,?_,?_,?_,?_,?_⟩
  · intro h
    have e := h x y
    rw [hx,hy,sup_idem,hxy] at e
    exact ne (e.symm.trans off)
  · intro u hu
    rw [norm_at,k_apply,hx] at hu
    exact hu.trans (embed_bot_le _)
  · intro u hu
    rw [norm_at,k_apply,hy] at hu
    exact hu.trans (embed_bot_le _)
  · apply ext_app
    intro u
    rw [norm_at,norm_at,k_apply,k_apply,hx,hy]
  · apply ext_app
    intro u
    simp only [norm_at,through_at,k_apply,hx,hy]
  intro h
  have e := h.strict
  rw [norm_at,sup_app,k_apply,k_apply,hxy] at e
  exact ne (e.trans off)

end Hstar.Observation.Completion.Projection
