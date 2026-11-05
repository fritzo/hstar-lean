module

public import Hstar.DefinableClosure
import Mathlib.Tactic.Widget.Calc

/-!
# DIV is SKJ-definable and has exactly two inhabitants

The witness is the finite term V K, using the verified operational least
fixed point in V. No universal type constructor A is used.
-/

@[expose] public section

namespace Hstar.Observation

namespace Code

def divApply (x : Code) : Code := .app (.ofTerm .div) x

end Code

namespace Behavior

theorem divApply_eq (x : Code) : ofCode (.divApply x) = app div (ofCode x) :=
  congrArg (fun f => app f (ofCode x)) (denote_eq .div).symm

theorem div_le_applyArgs (x : Code) (args : List Code) :
    app div (ofCode x) ≤ ofCode ((Code.divApply x).applyArgs args) := by
  have aux : ∀ (args : List Code) {f : Code}, app div (ofCode x) ≤ ofCode f →
      app div (ofCode x) ≤ ofCode (f.applyArgs args) := by
    intro args
    induction args with
    | nil => exact fun h => h
    | cons y ys ih =>
      intro f hf
      exact ih ((div_le_apply (ofCode x) (ofCode y)).trans (app_mono hf le_rfl))
  exact aux args (divApply_eq x).ge

theorem div_all_probes {x : Code} (hx : Converges x) (args : List Code) :
    Probe (.divApply x) args := by
  have h : ofCode x ≤ ofCode ((Code.divApply x).applyArgs args) :=
    (le_div (ofCode x)).trans (div_le_applyArgs x args)
  exact (converges_applyArgs _ args).mp (h .hole hx)

end Behavior

/-- Observable inputs are sent to TOP by the finite SKJ implementation. -/
theorem div_equiv_top {x : Code} (hx : Converges x) : Equiv (.divApply x) .top :=
  (equiv_top_iff_probes _).mpr (Behavior.div_all_probes hx)

/-- Unobservable inputs are sent to BOT by the finite SKJ implementation. -/
theorem div_equiv_bot {x : Code} (hx : ¬ Converges x) : Equiv (.divApply x) .bot := by
  apply Behavior.equiv_of_eq
  calc
    Behavior.ofCode (.divApply x) = Behavior.app Behavior.div (Behavior.ofCode x) :=
      Behavior.divApply_eq x
    _ = Behavior.app Behavior.div ⊥ :=
      congrArg (Behavior.app Behavior.div) (Behavior.sound ((equiv_bot_iff x).mpr hx))
    _ = ⊥ := Behavior.div_bot

namespace Behavior

/-- DIV's range is contained in the two distinct observation constants. -/
theorem div_range (x : Behavior) : app div x = ⊥ ∨ app div x = ⊤ := by
  induction x using Quotient.inductionOn with | h x
  by_cases hx : Converges x
  · exact Or.inr ((divApply_eq x).symm.trans (sound (div_equiv_top hx)))
  · exact Or.inl ((divApply_eq x).symm.trans (sound (div_equiv_bot hx)))

/-- These are exactly DIV's fixed points, not merely examples of them. -/
theorem div_fixed_iff (x : Behavior) : app div x = x ↔ x = ⊥ ∨ x = ⊤ := by
  constructor
  · intro h
    simpa only [h] using div_range x
  · rintro (rfl | rfl)
    · exact div_bot
    · exact div_top

theorem div_idempotent (x : Behavior) : app div (app div x) = app div x :=
  (div_fixed_iff _).mpr (div_range x)

/-- DIV is an extensive idempotent function, expressed by finite SKJ syntax. -/
theorem div_is_closure : Algebra.denote (.identity : Term) ≤ div ∧
    Algebra.comp div div = div := by
  constructor
  · apply Algebra.le_of_app_le
    intro x
    exact (Algebra.identity_apply x).le.trans (le_div x)
  · apply Algebra.ext
    intro x
    exact (Algebra.comp_apply div div x).trans (div_idempotent x)

/-- The independent DIV definability waypoint, with an explicit finite witness. -/
theorem div_definable : ∃ d : Term,
    Algebra.denote (.identity : Term) ≤ (Algebra.denote d : Behavior) ∧
    Algebra.comp (Algebra.denote d : Behavior) (Algebra.denote d) = Algebra.denote d ∧
    ∀ x : Behavior, app (Algebra.denote d) x = x ↔ x = ⊥ ∨ x = ⊤ := by
  refine ⟨.div, ?_⟩
  change Algebra.denote (.identity : Term) ≤ div ∧ Algebra.comp div div = div ∧ _
  exact ⟨div_is_closure.1, div_is_closure.2, div_fixed_iff⟩

end Behavior
end Hstar.Observation
