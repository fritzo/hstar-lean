module

public import Hstar.Oracle.SamplingHull
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.Callback

/-! # Input restriction preserves joins and composition
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
namespace Samples

namespace Deflation

variable {p q t : Completion}

theorem product_le (e : q ≤ I) : comp p q ≤ p := by
  apply le_of_app_le
  intro x
  rw [comp_apply]
  exact app_mono le_rfl ((app_mono e le_rfl).trans_eq (identity_apply _))

theorem product_le_right (e : p ≤ I) : comp p q ≤ q := by
  apply le_of_app_le
  intro x
  rw [comp_apply]
  exact (app_mono e le_rfl).trans_eq (identity_apply _)

theorem meet (d : p ≤ I) (e : q ≤ I) : t ≤ comp p q ↔ t ≤ p ∧ t ≤ q := by
  refine ⟨fun h => ⟨h.trans (product_le e),h.trans (product_le_right d)⟩,fun ⟨a,b⟩ => ?_⟩
  apply dense (a.trans d)
  intro v w
  refine le_trans ?_ (comp_mono (w.trans a) (w.trans b))
  apply le_of_app_le
  intro x
  rw [comp_apply,idem]

theorem compose (a b : EtaProjection) :
    piece (a.compose b) = comp (piece a) (piece b) := by
  unfold piece
  rw [EtaProjection.denote_compose]
  approximate_completion
  rfl

theorem live_comp {a b : EtaProjection} (e : a.topFlag = true) (d : b.topFlag = true) :
    (a.compose b).topFlag = true := by
  by_contra hn
  have h : (a.compose b).topFlag = false := by simpa using hn
  have u := app_mono (dead _ h) (le_refl TOP)
  rw [compose,comp_apply,live b d,live a e,bot_apply,embed_le_iff] at u
  exact Behavior.bot_ne_top (le_antisymm _root_.bot_le u)

theorem compose_input (d : p ≤ I) (e : q ≤ I) (a : Arrows p) (b : Arrows q) :
    comp (input p a) (input q b) ≤ app hull (comp p q) := by
  obtain ⟨⟨a,b'⟩,hb,ha⟩ := a
  obtain ⟨⟨c,d'⟩,hd,hc⟩ := b
  change comp (sample a) (sample c) ≤ _
  have h : piece (.arrow (c.compose a) (b'.compose d')) ≤ comp p q := by
    have v := comp_mono ha hc
    rw [← compose,EtaProjection.compose] at v
    exact v
  refine le_trans ?_ (covers ((product_le e).trans d) _ _ (live_comp hb hd) h)
  apply le_of_app_le
  intro f
  apply le_of_app_le
  intro x
  rw [comp_apply,atSample,atSample,atSample,compose,comp_apply]

theorem hull_comp (d : p ≤ I) (e : q ≤ I) :
    app hull (comp p q) = comp (app hull p) (app hull q) := by
  apply le_antisymm
  · exact (meet (inside d) (inside e)).mpr
      ⟨app_mono le_rfl (product_le e),app_mono le_rfl (product_le_right d)⟩
  rw [image d,image e]
  apply le_of_app_le
  intro f
  apply le_of_app_le
  intro x
  rw [comp_apply,iSup_app_left,iSup_app_left]
  refine iSup_le fun a => ?_
  rw [input,atSample,iSup_app_left,iSup_app_left]
  refine iSup_le fun b => ?_
  have h := app_mono (app_mono (compose_input d e a b) (le_refl f)) (le_refl x)
  rwa [comp_apply,input,atSample] at h

theorem hull_sup (p q : Completion) : app hull (p ⊔ q) = app hull p ⊔ app hull q := by
  apply le_antisymm _ (sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right))
  apply closure_le (sup_le_sup (le_closure step p) (le_closure step q))
  have u : ∀ x y, app step (x ⊔ y) = app step x ⊔ app step y := by
    intro x y
    apply ext_app
    intro f
    apply ext_app
    intro z
    simp only [step_at,peel_at,sup_app]
  rw [u]
  exact sup_le_sup (map_closure_le ..) (map_closure_le ..)

theorem restrictions_comp (d : p ≤ I) (e : q ≤ I) (r : Restriction p) (s : Restriction q) :
    Restriction (comp p q) :=
  (fixed ((product_le e).trans d)).mp (by rw [hull_comp d e,(fixed d).mpr r,(fixed e).mpr s])

theorem restrictions_sup (d : p ≤ I) (e : q ≤ I) (r : Restriction p) (s : Restriction q) :
    Restriction (p ⊔ q) :=
  (fixed (sup_le d e)).mp (by rw [hull_sup,(fixed d).mpr r,(fixed e).mpr s])

end Deflation

end Samples

end Hstar.Observation.Completion
