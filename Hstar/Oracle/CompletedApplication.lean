module

public import Hstar.Oracle.CompletedConstants
import Hstar.DataConstructors
import Mathlib.Order.CompleteLattice.Basic

/-!
# Application on the completed observation order

Apply concrete approximants in both positions and take their supremum.
Directed profile covers give the same result for any directed presentation
of either operand. In a term over an oracle, directedness lets both operands
use the same oracle approximant.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

/-- Concrete behaviors whose profiles lie below a completed element. -/
abbrev Below (X : Completion) := {x : Behavior // embed x ≤ X}

instance (X : Completion) : Nonempty (Below X) := ⟨⟨⊥, embed_bot_le X⟩⟩

theorem below_directed (X : Completion) : Directed (· ≤ ·) (fun x : Below X => x.val) := by
  intro x y
  exact ⟨⟨x.val ⊔ y.val, (embed_sup_le_iff _ _ _).mpr ⟨x.property, y.property⟩⟩,
    le_sup_left, le_sup_right⟩

theorem iSup_embed_below (X : Completion) : (⨆ x : Below X, embed x.val) = X := by
  apply le_antisymm (iSup_le fun x => x.property)
  intro args ha
  obtain ⟨x, hx, hX⟩ := X.covered ha
  exact (mem_iSup _ _).mpr ⟨⟨x, hX⟩, hx⟩

/-- Application of arbitrary unions of solvability profiles. -/
def app (F X : Completion) : Completion :=
  ⨆ f : Below F, ⨆ x : Below X, embed (Behavior.app f.val x.val)

theorem embed_app_le {F X : Completion} {f x : Behavior}
    (hf : embed f ≤ F) (hx : embed x ≤ X) : embed (Behavior.app f x) ≤ app F X :=
  le_iSup_of_le (⟨f, hf⟩ : Below F) (le_iSup_of_le (⟨x, hx⟩ : Below X) le_rfl)

theorem app_embed (f x : Behavior) : app (embed f) (embed x) = embed (Behavior.app f x) := by
  apply le_antisymm _ (embed_app_le le_rfl le_rfl)
  exact iSup_le fun g => iSup_le fun y => (embed_le_iff _ _).mpr
    (Behavior.app_mono ((embed_le_iff _ _).mp g.property) ((embed_le_iff _ _).mp y.property))

/-- Directed families of concrete approximants suffice in both positions. -/
theorem app_iSup_embed {ι κ : Sort*} [Nonempty ι] [Nonempty κ] (F : ι → Behavior) (X : κ → Behavior)
    (hF : Directed (· ≤ ·) F) (hX : Directed (· ≤ ·) X) :
    app (⨆ i, embed (F i)) (⨆ j, embed (X j)) = ⨆ i, ⨆ j, embed (Behavior.app (F i) (X j)) := by
  apply le_antisymm
  · refine iSup_le fun f => iSup_le fun x => ?_
    refine (embed_app_le_iSup hX f.val x.property).trans (iSup_le fun j => ?_)
    have h := embed_app_le_iSup hF (Behavior.box (X j)) f.property
    simp only [Behavior.box_apply] at h
    exact h.trans (iSup_le fun i => le_iSup_of_le i (le_iSup_of_le j le_rfl))
  · exact iSup_le fun i => iSup_le fun j =>
      embed_app_le (le_iSup (fun i => embed (F i)) i) (le_iSup (fun j => embed (X j)) j)

/-- A concrete binary operation on completed operands is the supremum of its instances. -/
theorem app_app_embed (op : Behavior) (R S : Completion) :
    app (app (embed op) R) S =
      ⨆ r : Below R, ⨆ s : Below S, embed (Behavior.app (Behavior.app op r.val) s.val) := by
  have hconst : Directed (· ≤ ·) (fun _ : Unit => op) := fun _ _ => ⟨(), le_rfl, le_rfl⟩
  have h := app_iSup_embed (fun _ : Unit => op) (fun r : Below R => r.val) hconst (below_directed R)
  simp only [iSup_const, iSup_embed_below] at h
  rw [h]
  simpa only [iSup_embed_below] using
    app_iSup_embed (fun r : Below R => Behavior.app op r.val) (fun s : Below S => s.val)
      (Directed.mono_comp (· ≤ ·) (fun _ _ hr => Behavior.app_mono le_rfl hr) (below_directed R))
      (below_directed S)

/-- Completed application agrees with evaluation using one shared oracle approximant. -/
theorem app_osem {ι : Sort*} [Nonempty ι] {X : ι → Behavior}
    (hX : Directed (· ≤ ·) X) (f x : OTerm) :
    app (OTerm.osem X f) (OTerm.osem X x) = OTerm.osem X (.app f x) := by
  rw [OTerm.osem, OTerm.osem, app_iSup_embed _ _ (OTerm.directed_interp hX f) (OTerm.directed_interp hX x)]
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun j => ?_
    obtain ⟨k, hik, hjk⟩ := hX i j
    exact ((embed_le_iff _ _).mpr (Behavior.app_mono (OTerm.interp_mono hik f)
      (OTerm.interp_mono hjk x))).trans (OTerm.embed_le_osem X (.app f x) k)
  · exact iSup_le fun i => le_iSup_of_le i (le_iSup_of_le i le_rfl)

end Hstar.Observation.Completion
