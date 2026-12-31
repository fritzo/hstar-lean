module

public import Hstar.KernelQuote.HeadRules
import Hstar.KernelQuote.HeadTrace

/-! # The non-bottom judgment is complete for finite programs -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation.Completion
open Reflection.Work
open DataTerms (value value_app)
local infixl:70 " ▹ " => Term.app
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top

open Observation (Code Converges Behavior)

namespace Head
variable {s : Bundle}

theorem nonzero (t : Term) :
    (Claim.nle t BOT).True ↔ (Algebra.denote t : Behavior) ≠ ⊥ := by
  rw [Claim.True,DataTerms.value_bot,value]
  constructor
  · intro h k
    exact h (by rw [k])
  intro h j
  exact h (embedding.injective (le_antisymm j (embed_bot_le _)))

theorem exact (i : rules ⊆ s) (j : Certified s) (t : Term) :
    Proves s (.nle t BOT) ↔ (Algebra.denote t : Behavior) ≠ ⊥ := by
  refine ⟨fun h => (nonzero t).mp (h.sound j), fun h => complete i ?_⟩
  rwa [Behavior.converges_iff_ne_bot,← Behavior.denote_eq]

theorem computes (i : rules ⊆ s) (j : Certified s) (t : Term) :
    Proves s (.nle t BOT) ↔ Converges (Code.ofTerm t) := by
  rw [exact i j,Behavior.converges_iff_ne_bot,← Behavior.denote_eq]

/-- Extending the theory soundly never enlarges this particular set of judgments. -/
theorem stable (i : rules ⊆ s) (j : Certified s) (t : Term) :
    Proves s (.nle t BOT) ↔ Proves rules (.nle t BOT) :=
  (exact i j t).trans (exact (fun _ h => h) certified t).symm

end Head

end Hstar.KernelQuote
