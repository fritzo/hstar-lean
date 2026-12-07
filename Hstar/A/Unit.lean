module

public import Hstar.A.Applications
import Hstar.AdjointPairs
import Hstar.Archive.GenericABindTraces
import Hstar.A.Reduction
import Hstar.CombinatorEquations

/-!
# The unit rule for A

Under the binder, the identity lies below the composite of the section
with the retraction:

```text
A r s. f r s I  ⊑  A r s. f r s (s ∘ r)
```

The callback may use the pair itself. The proof transfers each successful
observation through `GenericABind.admissible_unit_observation`, the form of
the open unit law for admissible pairs of D.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

local notation "A" => aConstructor
local notation "B" => (Algebra.denote Term.b : Behavior)
local notation "C" => (Algebra.denote Term.c : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "S" => (Algebra.denote Term.s : Behavior)
local notation "CB" => app C B
local notation "COMP" => Algebra.comp
local notation "TRAN(" f ", " x ")" => app (app C f) x
local notation "SUBS(" f ", " g ")" => app (app S f) g

/-- A three-argument callback followed by a fixed argument list. -/
private theorem exists_callback_applyList (f : Behavior) (xs : List Behavior) :
    ∃ F : Behavior, ∀ r s u, app (app (app F r) s) u = applyList (app (app (app f r) s) u) xs := by
  induction xs generalizing f with
  | nil => exact ⟨f, fun _ _ _ => rfl⟩
  | cons x xs ih =>
    let f₁ := app (app B (app B (app (app C C) x))) f
    have hf₁ (r s u : Behavior) : app (app (app f₁ r) s) u = app (app (app (app f r) s) u) x := by
      simp only [f₁, b_eval, tran_apply]
    obtain ⟨F, hF⟩ := ih f₁
    exact ⟨F, fun r s u => by rw [hF, hf₁]; rfl⟩

/-- The unit rule for A with callbacks given by their action on a pair. -/
theorem aBind_identity_le_unit (f g g' : Behavior)
    (hg : ∀ r s, app (app g r) s = app (app (app f r) s) I)
    (hg' : ∀ r s, app (app g' r) s = app (app (app f r) s) (COMP s r)) :
    app A g ≤ app A g' := by
  rw [← traces_le_iff]
  intro args hargs
  let xs := args.map ofCode
  have hpos : applyList (app A g) xs ≠ ⊥ := (trace_iff_applyList_ne_bot _ _).mp hargs
  apply (trace_iff_applyList_ne_bot _ _).mpr
  obtain ⟨F, hF⟩ := exists_callback_applyList f xs
  have hsrc : ∃ r s : Behavior, Algebra.Admissible r s ∧ app (app (app F r) s) I ≠ ⊥ := by
    by_contra hnone
    push Not at hnone
    apply hpos
    apply le_antisymm _ _root_.bot_le
    apply (aConstructor_head_le_iff g xs ⊥).mpr
    intro r s hadm
    rw [hg, ← hF, hnone r s hadm]
  obtain ⟨r, s, hadm, hne⟩ := GenericABind.admissible_unit_observation F hsrc
  intro hz
  apply hne
  apply le_antisymm _ _root_.bot_le
  have hle := aBind_instance_le g' xs hadm
  rw [hg', ← hF] at hle
  exact hle.trans hz.le

/-- Combinator form of the unit rule. -/
theorem aBind_identity_le_unit_source (f : Behavior) :
    app A TRAN(COMP C f, I) ≤ app A SUBS(COMP S f, CB) := by
  apply aBind_identity_le_unit f
  · intro r s
    rw [tran_apply, comp_apply, tran_apply]
  · intro r s
    rw [subs_apply, comp_apply, subs_apply, cb_app]

theorem aBind_section (f : Behavior) :
    app A (app (Algebra.denote Term.k) f) = app f (Top.top : Behavior) := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s _
    simpa only [applyList, k_apply] using app_mono (le_refl f) (_root_.le_top : s ≤ Top.top)
  · simpa only [applyList, k_apply] using
      aBind_instance_le (app (Algebra.denote Term.k) f) [] safety_generated.admissible

end Hstar.Observation.Behavior
