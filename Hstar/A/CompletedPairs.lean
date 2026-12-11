module

public import Hstar.Oracle.CompletedApplication
public import Hstar.A.Definable
import Mathlib.Order.CompleteLattice.Basic

/-!
# A as the supremum over completed admissible pairs

Composition and Church pairing are the embedded combinators applied to two
completed operands. Every choice of concrete approximants to the two fields
of an admissible completed pair is admissible. Their embedded pairs are bounded by A.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

/-- Composition in the completed observation order. -/
def comp (R S : Completion) : Completion := app (app (embed (Algebra.denote .b)) R) S

/-- Church pairing in the completed observation order. -/
def pair (R S : Completion) : Completion := app (app (embed (Algebra.denote .pair)) R) S

theorem A_eq_sSup_completedPairs :
    A = sSup {p | ∃ R S : Completion, comp R S ≤ embed (Algebra.denote .identity) ∧
      p = pair R S} := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨r, s, hrs, rfl⟩
    apply le_sSup
    refine ⟨embed r, embed s, ?_, ?_⟩
    · rw [comp, app_embed, app_embed, embed_le_iff]
      exact hrs
    · rw [pair, app_embed, app_embed]
      rfl
  · apply sSup_le
    rintro _ ⟨R, S, h, rfl⟩
    rw [comp, app_app_embed] at h
    rw [pair, app_app_embed]
    refine iSup_le fun r => iSup_le fun s => embed_pair_le_A ?_
    exact (embed_le_iff _ _).mp (iSup_le_iff.mp (iSup_le_iff.mp h r) s)

/-- The finite SKJ constructor realizes the supremum with both fields ranging over the completion. -/
theorem aConstructor_eq_sSup_completedPairs :
    embed (Algebra.denote .aConstructor) = sSup {p | ∃ R S : Completion,
      comp R S ≤ embed (Algebra.denote .identity) ∧ p = pair R S} :=
  aConstructor_eq_A.trans A_eq_sSup_completedPairs

end Hstar.Observation.Completion
