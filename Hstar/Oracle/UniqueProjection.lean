module

public import Hstar.Oracle.UniqueFix
public import Hstar.Oracle.ProjectionAlgebra
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Totality and uniqueness determine one another
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

theorem Projection.total_iff_unique (P : Projection) (f : Completion) :
    P.Total f ↔ UniqueFix (P.norm P f) ∧ app (P.norm P f) BOT = P.base := by
  constructor
  · intro t
    refine ⟨fun _ y h k => (t.bound h).trans ?_,t.strict⟩
    exact t.strict.ge.trans ((app_mono le_rfl (embed_bot_le y)).trans k)
  rintro ⟨u,b⟩ x h
  have k : app (P.norm P f) P.base = P.base := by
    rw [Projection.base,P.norm_right]
    exact b
  exact u (by rw [P.norm_right]; exact h) k.le

namespace UniqueFix
variable {f g : Completion}

theorem closure_bot (f : Completion) : app (app V f) BOT = app Y f :=
  le_antisymm (closure_le (embed_bot_le _) (unfold f).ge) (Y_le (map_closure_le f BOT))

theorem close_step (f x : Completion) :
    app (app V f) (app f (app (app V f) x)) = app f (app (app V f) x) :=
  closure_fixed (app_mono le_rfl (map_closure_le f x))

theorem iff_total (f : Completion) : UniqueFix f ↔ (Projection.ofClosure f).Total f := by
  constructor
  · intro u x h
    rw [Projection.norm_at] at h
    change app (app V f) x ≤ app (app V f) (app f (app (app V f) x)) at h
    rw [close_step] at h
    exact (u.upper h).trans_eq (closure_bot f).symm
  intro t
  apply iff_upper.mpr
  intro x hx
  have h : x ≤ app ((Projection.ofClosure f).norm (Projection.ofClosure f) f) x := by
    rw [Projection.norm_at]
    exact hx.trans ((app_mono le_rfl (le_closure f x)).trans (le_closure f _))
  exact (t.bound h).trans_eq (closure_bot f)

theorem close_right (f : Completion) : UniqueFix (comp f (app V f)) ↔ UniqueFix f := by
  have e : (Projection.ofClosure f).norm (Projection.ofClosure f) f = comp f (app V f) := by
    apply ext_app
    intro x
    rw [Projection.norm_at,comp_apply]
    exact close_step f x
  have k : app (comp f (app V f)) BOT = (Projection.ofClosure f).base := by
    change _ = app (app V f) BOT
    rw [comp_apply,closure_bot,← unfold]
  rw [iff_total f,Projection.total_iff_unique,e,and_iff_left k]

theorem close_left (f : Completion) : UniqueFix (comp (app V f) f) ↔ UniqueFix f :=
  (show UniqueFix (comp (app V f) f) ↔ UniqueFix (comp f (app V f)) from
    ⟨rotate,rotate⟩).trans (close_right f)

theorem down (u : UniqueFix g) (b : f ≤ g) (k : app g (app Y f) ≤ app Y f) :
    UniqueFix f := by
  apply iff_upper.mpr
  exact fun _ e => u (e.trans (app_mono b le_rfl)) k

theorem interval (u : UniqueFix g) (b : f ≤ g) (k : app Y g ≤ app Y f) :
    UniqueFix f := iff_upper.mpr fun _ e => (u.upper (e.trans (app_mono b le_rfl))).trans k

theorem constant (x : Completion) : UniqueFix (app K x) := by
  intro a b h k
  rw [k_apply] at h k
  exact h.trans k

theorem extremes (f : Completion) (h : app f TOP ≤ app Y f) : UniqueFix f :=
  iff_upper.mpr fun _ e => e.trans ((app_mono le_rfl (le_embed_top _)).trans h)

end UniqueFix
end Hstar.Observation.Completion
