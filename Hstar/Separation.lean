module

public import Hstar.Solvability

/-!
# Finite trace witnesses for failed comparisons

This is the observational starting point for the SEMI completeness argument.
The remaining Böhm-out problem is to replace these arbitrary trace arguments
by canonically generated probes suitable for a finite checker.
-/

@[expose] public section

namespace Hstar.Observation

theorem not_less_iff_trace (t u : Code) :
    ¬ Less t u ↔ ∃ args, Probe t args ∧ ¬ Probe u args := by
  constructor
  · intro h
    by_contra hn
    apply h
    apply ProbeLess.contextual
    intro args ht
    by_contra hu
    exact hn ⟨args, ht, hu⟩
  · rintro ⟨args, ht, hu⟩ h
    exact hu (h.probes args ht)

theorem probe_identity (x : Code) (args : List Code) :
    Probe .identity (x :: args) ↔ Probe x args := by
  simp only [Probe, List.cons_append, succeeds_identity]

/-- A failure below I has a finite trace whose suffix sends the first argument to BOT. -/
theorem not_less_identity_iff (t : Code) : ¬ Less t .identity ↔
    ∃ x args, Probe t (x :: args) ∧ ¬ Probe x args := by
  rw [not_less_iff_trace]
  constructor
  · rintro ⟨args, ht, hi⟩
    cases args with
    | nil => exact (hi converges_identity).elim
    | cons x xs => exact ⟨x, xs, ht, fun hx => hi ((probe_identity x xs).mpr hx)⟩
  · rintro ⟨x, args, ht, hx⟩
    exact ⟨x :: args, ht, fun hi => hx ((probe_identity x args).mp hi)⟩

end Hstar.Observation
