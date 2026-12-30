module

public import Hstar.Oracle.RelationPrograms
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Partial ranks as simulation inequalities

No ordinal, functionality or global ranking is needed. Every point
covered by the simulation inherits induction from the target graph.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "BOT" => embed (⊥ : Behavior)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)

theorem UniqueFix.observe {g r f x : Completion} (h : UniqueFix g)
    (sim : comp r f ≤ comp g r) (i : x ≤ app f x) : app r x ≤ app Y g := by
  apply h.upper
  have e := app_mono sim (le_refl x)
  rw [comp_apply,comp_apply] at e
  exact (app_mono le_rfl i).trans e

namespace DataPrograms
variable {α β : Type} (A : DataPrograms α) (B : DataPrograms β)
variable (E : α → α → Prop) (H : α → β → Prop) (T : β → β → Prop)

theorem simulation :
    comp (A.rel B H) (B.rel B T) ≤ comp (A.rel A E) (A.rel B H) ↔
      ∀ a i j, H a i → T i j → ∃ b, E a b ∧ H b j := by
  rw [rel_comp,rel_comp,rel_le]
  exact ⟨fun h a i j e d => h a j ⟨i,e,d⟩,by rintro h a j ⟨i,e,d⟩; exact h a i j e d⟩

theorem rel_right : comp (A.rel B H) B.project = A.rel B H := by
  rw [← B.rel_id,rel_comp]
  simp

theorem rel_left : comp A.project (A.rel B H) = A.rel B H := by
  rw [← A.rel_id,rel_comp]
  simp

theorem rel_base : app (A.rel A E) A.space.projection.base = A.space.projection.base := by
  have k : A.space.projection.base = app A.project BOT := rfl
  rw [k,← comp_apply,rel_right]
  refine le_antisymm ?_ ?_
  · have t : A.rel A E = A.space.projection.norm A.space.projection (A.rel A E) :=
      (A.rel_fixed A E).symm
    rw [t,Projection.norm_at]
    apply (A.normalizes.order _ _).mpr
    intro i _
    exact (A.rel_at A E _ i).mpr fun j _ =>
      Set.ext_iff.mp (A.normalizes.preserves BOT) j |>.mpr (bot_apply _)
  have e := app_mono (le_refl A.project) (embed_bot_le (app (A.rel A E) BOT))
  rwa [← comp_apply,rel_left] at e

theorem rel_induct {a : α} {i : β}
    (u : UniqueFix (A.rel A E))
    (sim : comp (A.rel B H) (B.rel B T) ≤ comp (A.rel A E) (A.rel B H))
    (live : H a i) {x : Completion} (h : app B.project x ≤ app (B.rel B T) x) :
    app x (B.point i) = BOT := by
  have t : app (A.rel B H) x ≤ A.space.projection.base := by
    have k : app B.project x ≤ app (B.rel B T) (app B.project x) := by
      rwa [← comp_apply,rel_right]
    have w := u.observe sim k
    rw [← comp_apply,rel_right] at w
    exact w.trans_eq (u.solve (A.rel_base E)).symm
  apply (A.rel_at B H x a).mp _ i live
  exact le_antisymm ((app_mono t le_rfl).trans_eq
    ((Set.ext_iff.mp (A.normalizes.preserves BOT) a).mpr (bot_apply _))) (embed_bot_le _)

end DataPrograms
end Hstar.Observation.Completion
