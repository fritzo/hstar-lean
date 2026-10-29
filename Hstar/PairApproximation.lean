module

public import Hstar.BohmCover
public import Hstar.GeneratedPairs

/-!
# Reducing A completeness to finite normal pairs

Approximate the two components successively in their actual observation
contexts. Downward closure preserves admissibility. No distributivity of
Church pairing over either component is used.
-/

@[expose] public section

namespace Hstar

namespace Algebra

variable {D : Type*} [SemilatticeSup D] [OrderedAlgebra D]

theorem admissible_mono {r s r' s' : D} (h : Admissible r s) (hr : r' ≤ r) (hs : s' ≤ s) :
    Admissible r' s' := (comp_mono hr hs).trans h

theorem admissible_sup_left (r r' s : D) :
    Admissible (r ⊔ r') s ↔ Admissible r s ∧ Admissible r' s := by
  simp only [admissible_iff, OrderedAlgebra.sup_app, sup_le_iff, forall_and]

end Algebra

namespace Observation

def Code.pair (r t : Code) : Code := .app (.app (.ofTerm .pair) r) t

theorem Behavior.ofCode_pair (r t : Code) :
    ofCode (.pair r t) = Algebra.pair (ofCode r) (ofCode t) := by
  change app (app (ofCode (.ofTerm .pair)) (ofCode r)) (ofCode t) = _
  rw [← denote_eq]
  rfl

/-- Every observation of an admissible pair is retained by an admissible normal pair. -/
theorem pair_context_bohm_approx (r t : Code) (c : Context)
    (hadm : Algebra.Admissible (Behavior.ofCode r) (Behavior.ofCode t))
    (h : Converges (c.fill (.pair r t))) :
    ∃ rb sb : Bohm 0,
      rb.denote Fin.elim0 ≤ Behavior.ofCode r ∧
      sb.denote Fin.elim0 ≤ Behavior.ofCode t ∧
      Algebra.Admissible (rb.denote Fin.elim0) (sb.denote Fin.elim0) ∧
      Converges (c.fill (.pair (.ofTerm rb.compile) (.ofTerm sb.compile))) := by
  let cr := c.compose (.appLeft (.appRight (.ofTerm .pair) .hole) t)
  have hr : Converges (cr.fill r) := by
    simpa only [cr, Context.fill_compose, Context.fill, Code.pair] using h
  obtain ⟨rb, hrb, hobs⟩ := context_bohm_approx r cr hr
  let cs := c.compose (.appRight (.app (.ofTerm .pair) (.ofTerm rb.compile)) .hole)
  have hs : Converges (cs.fill t) := by
    simpa only [cr, cs, Context.fill_compose, Context.fill] using hobs
  obtain ⟨sb, hsb, hobs'⟩ := context_bohm_approx t cs hs
  refine ⟨rb, sb, hrb, hsb, Algebra.admissible_mono hadm hrb hsb, ?_⟩
  simpa only [cs, Context.fill_compose, Context.fill, Code.pair] using hobs'

/-- A't arbitrary-pair upper bound is equivalent to its finite-normal-pair upper bound. -/
theorem admissible_pair_bound_iff_bohm (z : Behavior) :
    (∀ r t, Algebra.Admissible r t → Algebra.pair r t ≤ z) ↔
      (∀ rb sb : Bohm 0, Algebra.Admissible (rb.denote Fin.elim0) (sb.denote Fin.elim0) →
        Algebra.pair (rb.denote Fin.elim0) (sb.denote Fin.elim0) ≤ z) := by
  constructor
  · intro h rb sb hadm
    exact h _ _ hadm
  · intro h r t hadm
    induction r using Quotient.inductionOn with | h r
    induction t using Quotient.inductionOn with | h t
    induction z using Quotient.inductionOn with | h z
    change Algebra.pair (Behavior.ofCode r) (Behavior.ofCode t) ≤ Behavior.ofCode z
    rw [← Behavior.ofCode_pair]
    change Less (.pair r t) z
    intro c hc
    obtain ⟨rb, sb, _hrb, _hsb, hab, hobs⟩ := pair_context_bohm_approx r t c hadm hc
    have hb : Less (.pair (.ofTerm rb.compile) (.ofTerm sb.compile)) z := by
      change Behavior.ofCode _ ≤ Behavior.ofCode z
      rw [Behavior.ofCode_pair, code_compile_bohm, code_compile_bohm]
      exact h rb sb hab
    exact hb c hobs

end Observation
end Hstar
