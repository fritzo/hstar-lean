module

public import Hstar.Oracle.ComplementMask
public import Hstar.Oracle.RelativeCollection
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Strict complement witnesses yield all arithmetic tables
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Complement
open Generation
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "DIV" => embed Behavior.div
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
open Shallow

def HasChecks (M : Completion → Prop) (e : Completion) :=
  ∀ f, M f → ∃ w, M w ∧ check e w f = app (guard e) TOP

variable {D M : Completion → Prop} {e z s k : Completion}

theorem HasChecks.complements (c : HasChecks M e) (he : Enumerates D e) (hs : Selectable D) :
    RelativeComplements M D := by
  intro f mf
  obtain ⟨w,mw,a⟩ := c f mf
  exact ⟨w,mw,fun x d => ((check_iff he hs w f).mp a x d).1⟩

theorem HasChecks.tables (h : Splits z s k) (m : ClosedPrograms M)
    (hz : M z) (hs : M s) (hk : M k) (c : HasChecks M (orbit z s)) :
    RelativeTables M z s k :=
  (relative_tables_iff h m hz hs hk).mpr
    (c.complements (orbit_enumerates z s) h.selectable)

theorem HasChecks.arithmetic (h : Splits z s k) (m : ClosedPrograms M)
    (hz : M z) (hs : M s) (hk : M k) (c : HasChecks M (orbit z s))
    {Γ : Power.Ctx} (p : Power.Pred (.num :: Γ)) (a : Power.arith p = true)
    (me : M e) (fit : Fits z s Γ e) :
    ∃ w, M w ∧ ∀ x, Data z s x →
      (app w x = BOT ↔ (lower z s k p).Accepts (pair x e)) :=
  arithmetic_witness h m hz hs hk (c.complements (orbit_enumerates z s) h.selectable)
    p a me fit

/-- A uniform choice of witnesses reverses order at every datum. -/
theorem no_choice (he : Enumerates D e) (hs : Selectable D) {x : Completion} (hx : D x) :
    ¬ ∃ r, ∀ f, check e (app r f) f = app (guard e) TOP := by
  rintro ⟨r,h⟩
  have a f := ((check_iff he hs _ _).mp (h f) x hx).1
  have b := (a TOP).mpr (by rw [top_apply]; exact apart.symm)
  have c := (a BOT).mp (le_antisymm
    ((app_mono (app_mono le_rfl (embed_bot_le _)) le_rfl).trans_eq b) (embed_bot_le _))
  exact c (bot_apply _)

end Hstar.Observation.Completion.Reflection.Complement
