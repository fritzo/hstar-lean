module

public import Hstar.ContinuationPairs
public import Hstar.Eta.Compare
import Hstar.Eta.Extraction
import Hstar.Semi.Repair

/-!
# SEMI is definable in the concrete H* observation semantics

The original finite candidate is the required closure. Eta comparison,
exact generated type clashes, and finite error bubbling prove raise.
The independently proved repair theorem completes its range and fixed
point classification. No A completeness hypothesis is used.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

theorem semiCandidate_raise {f : Behavior} (hf : ¬ f ≤ Algebra.denote .identity) :
    app semiCandidate f = ⊤ :=
  semi_raise_of_bohm_clashes bohm_not_le_identity_clash f hf

theorem semiCandidate_eq_top_iff (f : Behavior) :
    app semiCandidate f = ⊤ ↔ ¬ f ≤ Algebra.denote .identity := by
  refine ⟨?_, semiCandidate_raise⟩
  intro he hle
  have hu : app semiCandidate f ≤ Algebra.denote .identity :=
    (app_mono (le_rfl : semiCandidate ≤ semiCandidate) hle).trans_eq semiCandidate_identity
  rw [he] at hu
  have hb := app_mono hu (le_rfl : (⊥ : Behavior) ≤ ⊥)
  rw [top_apply, identity_apply] at hb
  exact not_le_of_gt bot_lt_top hb

/-- The finite checker decides comparison with I once its source-weight bound is met. -/
theorem identityCompare_iff (fuel : Nat) (b : Bohm 0) (hw : b.weight ≤ fuel) :
    identityCompare fuel b = true ↔ b.denote Fin.elim0 ≤ Algebra.denote .identity := by
  refine ⟨fun h => identityCompare_sound fuel b h, ?_⟩
  intro hle
  cases hc : identityCompare fuel b with
  | true => rfl
  | false =>
    have he := (identity_failure_clash fuel b hw hc).raise
    exact False.elim (((semiCandidate_eq_top_iff _).mp he) hle)

theorem semiCandidate_range (f : Behavior) :
    app semiCandidate f = ⊥ ∨ app semiCandidate f = Algebra.denote .identity ∨
      app semiCandidate f = ⊤ := by
  by_cases hb : f = ⊥
  · subst f
    exact Or.inl semiCandidate_bot
  · by_cases hi : f ≤ Algebra.denote .identity
    · exact Or.inr (Or.inl (semiCandidate_eq_identity_of_le hb hi))
    · exact Or.inr (Or.inr (semiCandidate_raise hi))

theorem semiCandidate_fixed_iff (f : Behavior) :
    app semiCandidate f = f ↔ f = ⊥ ∨ f = Algebra.denote .identity ∨ f = ⊤ := by
  constructor
  · intro h
    simpa only [h] using semiCandidate_range f
  · rintro (rfl | rfl | rfl)
    · exact semiCandidate_bot
    · exact semiCandidate_identity
    · exact semiCandidate_top

theorem semiCandidate_is_closure :
    (Algebra.denote .identity : Behavior) ≤ semiCandidate ∧
      Algebra.comp semiCandidate semiCandidate = semiCandidate := by
  constructor
  · apply Algebra.le_of_app_le
    intro x
    exact (Algebra.identity_apply x).le.trans (semiCandidate_extensive x)
  · apply ext
    intro x
    rw [comp_apply, semiCandidate_idempotent]

/-- A finite closed SKJ closure with exactly BOT, I, TOP as fixed points. -/
theorem semi_definable : ∃ t : Term,
    (Algebra.denote .identity : Behavior) ≤ Algebra.denote t ∧
    Algebra.comp (Algebra.denote t : Behavior) (Algebra.denote t) = Algebra.denote t ∧
    ∀ x : Behavior, app (Algebra.denote t) x = x ↔
      x = ⊥ ∨ x = Algebra.denote .identity ∨ x = ⊤ := by
  refine ⟨.semiCandidate, ?_⟩
  rw [denote_semiCandidate]
  exact ⟨semiCandidate_is_closure.1, semiCandidate_is_closure.2, semiCandidate_fixed_iff⟩

/-- The earlier conditional greatest-partner case now follows from full SEMI raise. -/
theorem evalAt_identity_greatest_section (t : Behavior) :
    Algebra.Admissible (evalAt (Algebra.denote .identity)) t ↔ t ≤ wideSemiContinuation :=
  evalAt_identity_greatest_section_of_raise (fun _ hf => semiCandidate_raise hf) t

end Hstar.Observation.Behavior
