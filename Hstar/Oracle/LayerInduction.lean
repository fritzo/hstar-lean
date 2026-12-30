module

public import Hstar.Oracle.LayerFold
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Eliminating logic from induction on the entire generated carrier
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation.Layer
open Shallow.Basis (concrete hd_pair tl_pair)
local notation "BOT" => embed (⊥ : Behavior)

open DataTerms
local notation "DIV" => embed Behavior.div

namespace Shape
variable {a : Shape} {f dec : Term} {b p : Completion}

/-- The direct test for vanishing on the datatype. -/
def scan (a : Shape) (f : Term) := value (enumTerm a.transformer f)

theorem scan_iff (a : Shape) (f : Term) (p : Completion) :
    app (a.scan f) p = BOT ↔ ∀ x ∈ a.data f, app p x = BOT := by
  rw [scan,value_enum,enumerates a.presents a.regular.mono (value f)]
  constructor
  · intro h x hx
    exact le_antisymm ((le_iSup_of_le ⟨x,hx⟩ le_rfl).trans_eq h) (embed_bot_le _)
  intro h
  exact le_antisymm (iSup_le fun x => (h x.val x.property).le) (embed_bot_le _)

namespace Checks
variable (h : a.Checks f dec)
include h

theorem strict_iff (z : app (a.scan f) (app (a.body dec b) BOT) = BOT) :
    app (a.restrictTo f) p ≤ app (a.restrictTo f) (app (a.body dec b) p) ↔
      app (a.scan f) p = BOT := by
  rw [scan_iff] at z ⊢
  constructor
  · intro l x hx
    have r : app (a.restrictTo f) (app (a.body dec b) BOT) ≤ app (a.restrictTo f) BOT := by
      apply (h.comparison ..).mpr
      intro y hy
      rw [z _ hy,bot_apply]
    have u := (h.comparison ..).mp (h.sandwich l r) x hx
    rw [bot_apply] at u
    exact le_antisymm u (embed_bot_le _)
  intro m
  apply (h.comparison ..).mpr
  intro x hx
  rw [m _ hx]
  exact embed_bot_le _

/-- A single order comparison tests preservation of a zero set. -/
theorem hereditary (z : app (a.scan f) (app (a.body dec b) BOT) = BOT) :
    app (a.restrictTo f) p ≤ app (a.restrictTo f) (comp DIV (app (a.body dec b) p)) ↔
      app (a.scan f) p = BOT := by
  have eq (q : Completion) : comp DIV (app (a.body dec b) q) = app (a.body dec (comp DIV b)) q := by
    apply ext_app
    intro x
    rw [comp_apply,body_at,body_at,comp_apply]
  rw [eq]
  apply h.strict_iff
  rw [← eq,scan_iff]
  intro x hx
  rw [comp_apply,(scan_iff ..).mp z x hx,app_embed,Behavior.div_bot]

theorem erase_div (z : app (a.scan f) (app (a.body dec b) BOT) = BOT)
    (l : app (a.restrictTo f) p ≤ app (a.restrictTo f) (comp DIV (app (a.body dec b) p))) :
    app (a.restrictTo f) p ≤ app (a.restrictTo f) (app (a.body dec b) p) :=
  (h.strict_iff z).mpr ((h.hereditary z).mp l)

end Checks
end Shape

end Hstar.Observation.Completion.Generation.Layer
