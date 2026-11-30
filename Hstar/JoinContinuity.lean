module

public import Hstar.Semi.Join
public import Hstar.ObservationCompletion
import Hstar.ObservationContinuity

/-!
# Nonempty trace covers through join-preserving functions

Binary join preservation and finite-observation continuity suffice to
transport a nonempty trace cover through application. The family of inputs
whose images lie below the target is closed under binary joins, so it
combines all demands made by a context, including duplicated arguments.
No preservation of bottom is required.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

/-- An image bound follows from a nonempty trace cover of the argument.
The covering values need not form a directed family. -/
theorem PreservesJoin.app_le_of_trace_cover {g x z : Behavior} (hg : PreservesJoin g)
    (hne : ∃ y, app g y ≤ z)
    (hcover : ∀ args, args ∈ x.traces →
      ∃ y, args ∈ y.traces ∧ app g y ≤ z) : app g x ≤ z := by
  induction x using Quotient.inductionOn with | h x
  induction g using Quotient.inductionOn with | h g
  induction z using Quotient.inductionOn with | h z
  change PreservesJoin (ofCode g) at hg
  let family : Set Code := {code | app (ofCode g) (ofCode code) ≤ ofCode z}
  have hfamily : family.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    induction y using Quotient.inductionOn with | h y
    exact ⟨y, hy⟩
  have hdir : ∀ b ∈ family, ∀ d ∈ family, ∃ e ∈ family, Less b e ∧ Less d e := by
    intro b hb d hd
    refine ⟨.join b d, ?_, ?_, ?_⟩
    · change app (ofCode g) (ofCode b ⊔ ofCode d) ≤ ofCode z
      rw [hg]
      exact sup_le hb hd
    · change ofCode b ≤ ofCode b ⊔ ofCode d
      exact le_sup_left
    · change ofCode d ≤ ofCode b ⊔ ofCode d
      exact le_sup_right
  have hprofiles : ∀ args, Probe x args → ∃ b ∈ family, Probe b args := by
    intro args ha
    obtain ⟨y, hy, hb⟩ := hcover args ha
    induction y using Quotient.inductionOn with | h y
    exact ⟨y, hb, hy⟩
  change Less (.app g x) z
  intro c hc
  obtain ⟨b, hb, hh⟩ := context_profile_cover hfamily hdir hprofiles
    (c.compose (.appRight g .hole)) (by simpa only [Context.fill_compose, Context.fill] using hc)
  exact hb c (by simpa only [Context.fill_compose, Context.fill] using hh)

end Hstar.Observation.Behavior
