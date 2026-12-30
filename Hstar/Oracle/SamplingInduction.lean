module

public import Hstar.Oracle.SamplingPositive
import Hstar.Oracle.CompletedOrder

/-! # Induction on the domain of a least fixed point by one absorption equation
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Samples
open Generation
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
variable {r s u : Completion}

theorem domain_of_comp (h : comp r s = r) {x : Completion} (d : Domain r x) :
    Domain s x := by
  apply domain_iff.mpr
  intro f
  rw [← domain_iff.mp d (app s f),← comp_apply,h,domain_iff.mp d]

theorem absorbs_iff (h : Restriction r) :
    comp r s = r ↔ ∀ x, Domain r x → Domain s x := by
  refine ⟨fun e _ => domain_of_comp e,fun a => ?_⟩
  apply Uses.absorb
  exact Supported.increase (uses_self.mpr h) a

namespace Positive

variable (h : Positive u)
include h

theorem induction (d : ∀ x, Domain (app u s) x → Domain s x) :
    Uses (app Y u) s :=
  Uses.fixed fun _ a => Supported.increase (h a) d

/-- No restriction hypothesis on the proposed invariant. -/
theorem absorb (d : comp (app u s) s = app u s) : comp (app Y u) s = app Y u :=
  (h.induction fun _ => domain_of_comp d).absorb

theorem least (x : Completion) :
    Domain (app Y u) x ↔ ∀ s, comp (app u s) s = app u s → Domain s x := by
  refine ⟨fun a _ d => domain_of_comp (h.absorb d) a,fun a => a (app Y u) ?_⟩
  rw [← fixed_at]
  exact h.fixed.idem

theorem domain_induction (x : Completion) :
    Domain (app Y u) x ↔ ∀ s, (∀ y, Domain (app u s) y → Domain s y) → Domain s x :=
  ⟨fun a _ d => (h.induction d).includes a,
    fun p => (h.least x).mpr fun s e => p s fun _ => domain_of_comp e⟩

theorem comparison (e : ∀ s, Uses (app u s) (app r s)) :
    comp (app Y u) (app Y r) = app Y u := by
  apply h.absorb
  simpa only [← fixed_at] using (e (app Y r)).absorb

end Positive

end Samples

end Hstar.Observation.Completion
