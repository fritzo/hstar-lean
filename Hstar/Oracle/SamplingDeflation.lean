module

import Hstar.Oracle.CompletedOrder
import Hstar.Bohm.Cover
import Hstar.Oracle.CompletedLimits
public import Hstar.ProjectionComposition
public import Hstar.Oracle.CompletedApplication
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Bound.Init
import Mathlib.Tactic.SetLike

/-! # Decomposing completed maps below identity into finite projections
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
namespace Samples

namespace Deflation

def piece (a : EtaProjection) := embed a.denote
def sample (a : EtaProjection) := piece (.arrow a .identity)

theorem bound (a : EtaProjection) : piece a ≤ I :=
  (embed_le_iff ..).mpr (Behavior.EtaProjection_le_identity a)

theorem lower (a : EtaProjection) (x : Completion) : app (piece a) x ≤ x :=
  (app_mono (bound a) le_rfl).trans_eq (identity_apply x)

theorem idem (a : EtaProjection) (x : Completion) :
    app (piece a) (app (piece a) x) = app (piece a) x := by
  unfold piece
  approximate_completion
  rw [← Behavior.comp_apply,Behavior.EtaProjection_idempotent]

theorem arrow (a b : EtaProjection) (f x : Completion) :
    app (app (piece (.arrow a b)) f) x = app (piece b) (app f (app (piece a) x)) := by
  unfold piece
  approximate_completion
  exact Behavior.projectionArrow_apply ..

theorem atSample (a : EtaProjection) (f x : Completion) :
    app (app (sample a) f) x = app f (app (piece a) x) := by
  rw [sample,arrow]
  exact identity_apply _

theorem live (b : EtaProjection) (e : b.topFlag = true) : app (piece b) TOP = TOP := by
  rw [piece,app_embed,b.top_value,e,ite_eq_left rfl]

theorem dead (b : EtaProjection) (e : b.topFlag = false) : piece b ≤ BOT := by
  apply bot_of_top
  rw [piece,app_embed,b.top_value,e,ite_eq_right (by decide : ¬ false = true)]

variable {p t : Completion}

/-- The order comparison uses only finite pieces, even for a completed upper bound. -/
theorem dense (d : p ≤ I) (u : ∀ a, piece a ≤ p → piece a ≤ t) : p ≤ t := by
  intro args h
  obtain ⟨f,hf,v⟩ := p.covered h
  induction f using Quotient.inductionOn with
  | h f =>
    obtain ⟨b,hb,z⟩ := bohm_head_cover f args hf
    have e := ((embed_le_iff ..).mpr hb).trans v
    obtain ⟨a,k⟩ := Behavior.bohm_le_identity_projection b ((embed_le_iff ..).mp (e.trans d))
    rw [k] at e
    apply u a e
    rw [piece,← k,← code_compile_bohm]
    exact z

theorem below (d : p ≤ I)
    (u : ∀ a (b : EtaProjection), b.topFlag = true → piece (.arrow a b) ≤ p → sample a ≤ t) : p ≤ t := by
  apply dense d
  intro q
  induction q with
  | bot => exact fun _ => embed_bot_le _
  | identity =>
    have e : sample .identity = I := by
      apply ext_app
      intro f
      apply ext_app
      intro x
      rw [atSample,identity_apply,show piece .identity = I from rfl,identity_apply]
    intro h
    exact e.ge.trans (u .identity .identity rfl (e.le.trans h))
  | join a b ha hb =>
    rw [show piece (.join a b) = piece a ⊔ piece b from embed_sup ..]
    exact fun h => sup_le (ha (le_sup_left.trans h)) (hb (le_sup_right.trans h))
  | arrow a b _ _ =>
    intro h
    apply le_of_app_le
    intro f
    apply le_of_app_le
    intro x
    rw [arrow]
    cases e : b.topFlag with
    | false =>
      exact (app_mono (dead b e) le_rfl).trans ((bot_apply _).le.trans (embed_bot_le _))
    | true =>
      apply (lower b _).trans
      rw [← atSample]
      exact app_mono (app_mono (u a b e h) le_rfl) le_rfl

end Deflation

end Samples

end Hstar.Observation.Completion
