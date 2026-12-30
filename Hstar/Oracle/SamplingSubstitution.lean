module

public import Hstar.Oracle.SamplingProjection
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.Semantic

/-! # Pointwise substitution and the greatest element of a fiber
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
open Generation
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
local notation "DIV" => embed Behavior.div

local notation "S" => embed (Algebra.denote Term.s)
local notation "K" => embed (Algebra.denote Term.k)
namespace Samples

/-- The unary program r absorbs its own insertion into any pointwise context. -/
def Substitution (r : Completion) :=
  ∀ h f, app r (app (app S h) (app r f)) = app r (app (app S h) f)

/-- Off this set, changing inputs has no effect on the comparison. -/
def Supported (D : Completion → Prop) (r : Completion) :=
  ∀ f g, (∀ x, D x → app f x ≤ app g x) → app r f ≤ app r g

variable {r f g : Completion}

theorem Restriction.subst (d : Restriction r) : Substitution r := by
  intro h f
  apply (d.compare ..).mpr
  intro x u
  rw [subs_apply,subs_apply,domain_iff.mp u]

namespace Substitution

variable (h : Substitution r)
include h

theorem context (e : app r f = app r g) (t : Completion) :
    app r (app (app S t) f) = app r (app (app S t) g) := by rw [← h t f,e,h]

theorem post (t f : Completion) : app r (comp t (app r f)) = app r (comp t f) := by
  have step (g : Completion) : app (app S (app K t)) g = comp t g := by
    apply ext_app
    intro x
    rw [subs_apply,k_apply,comp_apply]
  rw [← step,← step,h]

theorem idem (f : Completion) : app r (app r f) = app r f := by
  have e (g : Completion) : comp I g = g := by
    apply ext_app
    intro x
    rw [comp_apply,identity_apply]
  simpa only [e] using h.post I f

theorem join (x y : Completion) :
    app r (x ⊔ app r y) = app r (x ⊔ y) := by
  have step (g : Completion) : app (app S (comp J x)) g = x ⊔ g := by
    apply ext_app
    intro u
    rw [subs_apply,comp_apply,j_apply,sup_app]
  rw [← step,← step,h]

theorem join_of (x : Completion) (e : app r f = app r g) :
    app r (x ⊔ f) = app r (x ⊔ g) := by rw [← h.join x f,e,h.join]

theorem join_bound (a : app r f ≤ app r g) {t : Completion} (b : app r t ≤ app r g) :
    app r (f ⊔ t) ≤ app r g := by
  rw [← h.join,sup_comm,← h.join,← h.idem g]
  exact app_mono le_rfl (sup_le b a)

/-- Each fiber has a largest member, even when r does not preserve joins. -/
theorem residual (g : Completion) : app r (ruleStep Set.univ r (app r g)) = app r g := by
  let D := {b : Behavior // app r (embed b) ≤ app r g}
  have : Nonempty D := ⟨⟨⊥,app_mono le_rfl (embed_bot_le _)⟩⟩
  have hd : Directed (· ≤ ·) (fun b : D => b.val) := by
    intro a b
    refine ⟨⟨a.val ⊔ b.val, ?_⟩,le_sup_left,le_sup_right⟩
    rw [embed_sup]
    exact h.join_bound a.property b.property
  have u : ruleStep Set.univ r (app r g) ≤ ⨆ b : D, embed b.val := by
    apply ruleStep_le.mpr
    intro y _ hy
    refine (iSup_embed_below y).ge.trans (iSup_le fun b => ?_)
    exact le_iSup_of_le (⟨b.val,(app_mono le_rfl b.property).trans hy⟩ : D) le_rfl
  refine le_antisymm ((app_mono le_rfl u).trans ?_)
    (app_mono le_rfl (ruleStep_le.mp le_rfl g (Set.mem_univ _) le_rfl))
  rw [app_directed_embed _ hd]
  exact iSup_le fun b => b.property

end Substitution

end Samples

end Hstar.Observation.Completion
