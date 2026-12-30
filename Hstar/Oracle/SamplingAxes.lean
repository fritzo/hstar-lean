module

public import Hstar.Oracle.SamplingOutput
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedClosure
public import Hstar.Oracle.SamplingHull
import Hstar.Oracle.SamplingNucleus

/-! # Interaction between input and output restrictions
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
namespace Samples

namespace Deflation

variable {p q : Completion}

theorem nonempty (d : p ≤ I) (e : p ≠ BOT) : Nonempty (Arrows p) := by
  by_contra h
  apply e
  refine le_antisymm (below d ?_) (embed_bot_le _)
  exact fun a b t u => (h ⟨⟨(a,b),t,u⟩⟩).elim

theorem out_hull (d : p ≤ I) (e : p ≠ BOT) : out (app hull p) = I := by
  obtain ⟨⟨⟨a,b⟩,hb,ha⟩⟩ := nonempty d e
  refine le_antisymm (out_le (inside d)) ?_
  have h := out_mono (covers d a b hb ha)
  rwa [sample,out_arrow,show piece .identity = I from rfl] at h

theorem retain_hull (d : p ≤ I) (e : p ≠ BOT) : retain (app hull p) = I := by
  rw [retain,out_hull d e]
  apply ext_app
  intro f
  apply ext_app
  intro x
  change app (comp I f) x = _
  rw [comp_apply,identity_apply,identity_apply]

theorem hull_retain (d : p ≤ I) (e : p ≠ BOT) : app hull (retain p) = I := by
  obtain ⟨⟨⟨a,b⟩,hb,ha⟩⟩ := nonempty d e
  have h : piece (.arrow .identity b) ≤ retain p := by
    apply le_of_app_le
    intro f
    apply le_of_app_le
    intro x
    have u := out_mono ha
    change out (piece (.arrow a b)) ≤ _ at u
    rw [out_arrow] at u
    rw [arrow,show piece .identity = I from rfl,identity_apply,retain_at]
    exact app_mono u le_rfl
  refine le_antisymm (inside (retain_le d)) ?_
  have w := covers (retain_le d) .identity b hb h
  apply le_of_app_le
  intro f
  apply le_of_app_le
  intro x
  have m := app_mono (app_mono w (le_refl f)) (le_refl x)
  rw [atSample,show piece .identity = I from rfl,identity_apply] at m
  rwa [identity_apply]

theorem hull_bot : app hull BOT = BOT := by
  apply closure_fixed
  rw [step_at]
  apply le_of_app_le
  intro f
  apply le_of_app_le
  intro x
  simp only [peel_at,bot_apply,le_refl]

theorem out_bot : out BOT = BOT := by
  apply ext_app
  intro f
  simp only [out_at,bot_apply]

theorem retain_bot : retain BOT = BOT := by
  apply ext_app
  intro f
  apply ext_app
  intro x
  rw [retain_at,out_bot,bot_apply,bot_apply,bot_apply]

theorem commute_outputs (d : p ≤ I) : app hull (retain p) = retain (app hull p) := by
  by_cases h : p = BOT
  · rw [h,hull_bot,retain_bot,hull_bot]
  rw [hull_retain d h,retain_hull d h]

theorem both (d : p ≤ I) (a : Restriction p) (b : retain p = p) : p = BOT ∨ p = I := by
  by_cases h : p = BOT
  · exact .inl h
  exact .inr (by simpa only [(fixed d).mpr a,b] using retain_hull d h)

def rectangle (p : Completion) := comp (app hull p) (retain p)

theorem rectangle_le (d : p ≤ I) : rectangle p ≤ I :=
  (product_le (retain_le d)).trans (inside d)

theorem rectangle_extensive (d : p ≤ I) : p ≤ rectangle p :=
  (meet (inside d) (retain_le d)).mpr ⟨le_closure step p,retain_extensive d⟩

theorem rectangle_mono (u : p ≤ q) : rectangle p ≤ rectangle q :=
  comp_mono (app_mono le_rfl u) (app_mono le_rfl (out_mono u))

theorem rectangle_fixed (d : p ≤ I) : rectangle (rectangle p) = rectangle p := by
  apply le_antisymm _ (rectangle_extensive (rectangle_le d))
  have a : rectangle p ≤ app hull p := product_le (retain_le d)
  have b : rectangle p ≤ retain p := product_le_right (inside d)
  refine comp_mono ((least (inside d) (restrict d)).mpr a) ?_
  exact app_mono le_rfl ((retain_le_iff (rectangle_le d)).mp b)

theorem rectangle_comp (d : p ≤ I) (e : q ≤ I) :
    rectangle (comp p q) = comp (rectangle p) (rectangle q) := by
  unfold rectangle
  rw [hull_comp d e,retain_comp d e]
  have w (t : Completion) : t ≤ comp (comp (app hull p) (app hull q)) (comp (retain p) (retain q)) ↔
      t ≤ comp (comp (app hull p) (retain p)) (comp (app hull q) (retain q)) := by
    simp only [meet ((product_le (inside e)).trans (inside d))
      ((product_le (retain_le e)).trans (retain_le d)),
      meet ((product_le (retain_le d)).trans (inside d))
        ((product_le (retain_le e)).trans (inside e)),meet (inside d) (inside e),
      meet (retain_le d) (retain_le e),meet (inside d) (retain_le d),meet (inside e) (retain_le e)]
    exact and_and_and_comm
  exact le_antisymm ((w _).mp le_rfl) ((w _).mpr le_rfl)

end Deflation

end Samples

end Hstar.Observation.Completion
