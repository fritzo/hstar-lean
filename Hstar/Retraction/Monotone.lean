module

public import Mathlib.Order.FixedPoints
public import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Retraction.Fill
import Hstar.Retraction.Completed

/-! # Monotone selection exists, but loses a specific increasing limit

Take the supremum of the idempotents below the input *in the complete
lattice of fixed points of squaring*. Its inclusion into the observation
completion is monotone. The inclusion need not preserve that supremum.
-/

@[expose] public noncomputable section

namespace Hstar.Retraction

open Observation Completion

def square : Completion →o Completion where
  toFun x := comp x x
  monotone' := fun _ _ h => comp_mono h h

def lower (x : Completion) : Set (Function.fixedPoints square) :=
  {y | y.val ≤ x}

def select (x : Completion) : Completion := (sSup (lower x)).val

theorem select_mono : Monotone select := by
  intro x y h
  change sSup (lower x) ≤ sSup (lower y)
  exact sSup_le_sSup (fun _ hx => le_trans hx h)

theorem select_idempotent (x : Completion) : comp (select x) (select x) = select x :=
  (sSup (lower x)).property

theorem select_fixed (x : Completion) (hx : comp x x = x) : select x = x := by
  let y : Function.fixedPoints square := ⟨x, hx⟩
  have he : sSup (lower x) = y :=
    le_antisymm (sSup_le fun _ h => h) (le_sSup (show y ∈ lower x from le_refl x))
  exact congrArg Subtype.val he

/-- The same increasing chain separates every monotone selector from
preservation of directed suprema. -/
theorem selector_limit_gap (P : Completion → Completion) (hm : Monotone P)
    (idem : ∀ x, comp (P x) (P x) = P x)
    (fixes : ∀ x, comp x x = x → P x = x) :
    (⨆ n, P (embed (Behavior.unfold step n))) < P (embed fill) := by
  refine lt_of_le_not_ge (iSup_le fun n =>
    hm ((embed_le_iff _ _).mpr (Behavior.unfold_le_fixed step n))) ?_
  intro h
  have hf (g : Behavior) (hg : Algebra.comp g g = g) : P (embed g) = embed g := by
    apply fixes
    approximate_completion
    exact hg
  obtain ⟨n, hn⟩ := not_le_square_of_limit P hm h hf
  exact hn n le_rfl (idem _).ge

theorem select_limit_gap :
    (⨆ n, select (embed (Behavior.unfold step n))) < select (embed fill) :=
  selector_limit_gap select select_mono select_idempotent select_fixed

end Hstar.Retraction
