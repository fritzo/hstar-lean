module

import Hstar.Head.Readback
import Hstar.StrictPairCompleteness
public import Hstar.Semi.Candidate
import Hstar.Semi

/-!
# The SEMI wall

Comparison with the identity is equivalent to divergence on closed terms.
SEMI turns `f <= I` into the divergence of `SEMI f BOT`, and DIV turns the
divergence of `x` into `DIV x <= I`. Both reductions are syntactic.
-/

@[expose] public section

namespace Hstar.Observation

namespace Behavior

/-- `f <= I` exactly when `SEMI f BOT` diverges. -/
theorem le_identity_iff_semi_bot (f : Behavior) :
    f ≤ Algebra.denote .identity ↔ app (app semiCandidate f) ⊥ = ⊥ := by
  constructor
  · intro hf
    rcases semiCandidate_range f with h | h | h
    · rw [h, bot_apply]
    · rw [h, identity_apply]
    · exact False.elim (((semiCandidate_eq_top_iff f).mp h) hf)
  · intro hb
    by_contra hf
    rw [semiCandidate_raise hf, top_apply] at hb
    exact bot_ne_top hb.symm

/-- `DIV x <= I` exactly when `x` diverges. -/
theorem div_le_identity_iff (x : Behavior) :
    app div x ≤ Algebra.denote .identity ↔ x = ⊥ := by
  constructor
  · intro h
    by_contra hx
    rw [div_eq_top_of_ne_bot hx] at h
    have hb := app_mono h (le_rfl : (⊥ : Behavior) ≤ ⊥)
    rw [top_apply, identity_apply] at hb
    exact not_le_of_gt bot_lt_top hb
  · rintro rfl
    rw [div_bot]
    exact _root_.bot_le

/-- Admissibility of `(f, I)` is the same comparison with the identity. -/
theorem admissible_identity_iff (f : Behavior) :
    Algebra.Admissible f (Algebra.denote .identity) ↔ f ≤ Algebra.denote .identity := by
  rw [Algebra.admissible_iff]
  constructor
  · intro h
    apply Algebra.le_of_app_le
    intro x
    have hx := h x
    rw [Algebra.identity_apply] at hx ⊢
    exact hx
  · intro h x
    rw [Algebra.identity_apply]
    exact (app_mono h le_rfl).trans_eq (Algebra.identity_apply x)

end Behavior

open Behavior

/-- Closed-term form: `t <= I` iff the term `SEMI t BOT` does not converge. -/
theorem le_identity_iff_not_converges (t : Term) :
    (Algebra.denote t : Behavior) ≤ Algebra.denote .identity ↔
      ¬ Converges (Code.ofTerm (.app (.app .semiCandidate t) .bottom)) := by
  rw [converges_iff_ne_bot, ← denote_eq, not_not, le_identity_iff_semi_bot]
  have he : (Algebra.denote (.app (.app .semiCandidate t) .bottom) : Behavior) =
      app (app semiCandidate (Algebra.denote t)) ⊥ := by
    have hb : (Algebra.denote .bottom : Behavior) = ⊥ := denote_bottom
    calc (Algebra.denote (.app (.app .semiCandidate t) .bottom) : Behavior)
        = app (app (Algebra.denote .semiCandidate) (Algebra.denote t))
            (Algebra.denote .bottom) := rfl
      _ = app (app semiCandidate (Algebra.denote t)) ⊥ := by rw [hb, denote_semiCandidate]
  rw [he]

/-- Closed-term form: `t` converges iff `DIV t <= I` fails. -/
theorem converges_iff_not_div_le_identity (t : Term) :
    Converges (Code.ofTerm t) ↔
      ¬ (Algebra.denote (.app .div t) : Behavior) ≤ Algebra.denote .identity := by
  rw [converges_iff_ne_bot, ← denote_eq]
  change _ ↔ ¬ app div (Algebra.denote t) ≤ _
  rw [div_le_identity_iff]

/-- Closed-term form for admissible pairs: `(t, I)` is admissible iff the
term `SEMI t BOT` does not converge. -/
theorem admissible_identity_iff_not_converges (t : Term) :
    Algebra.Admissible (Algebra.denote t : Behavior) (Algebra.denote .identity) ↔
      ¬ Converges (Code.ofTerm (.app (.app .semiCandidate t) .bottom)) := by
  rw [admissible_identity_iff, le_identity_iff_not_converges]

end Hstar.Observation
