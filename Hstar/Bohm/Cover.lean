module

public import Hstar.NormalReadback
public import Hstar.Bohm.Approximation
import Hstar.Head.Readback

/-!
# Observational Böhm approximation

Every successful solvability observation is retained by a finite normal
approximant below the source. Joins are allowed at every tree node. The
finite-demand induction tracks the source computation only, so no bound
on the compiled approximant's runtime is required.
-/

@[expose] public section

namespace Hstar.Observation

def bohmReadback (fuel : Nat) (t : Code) : Bohm 0 :=
  normalReadback fuel (.const t : HeadExpr (Fin 0))

theorem bohmReadback_le (fuel : Nat) (t : Code) :
    (bohmReadback fuel t).denote Fin.elim0 ≤ Behavior.ofCode t :=
  normalReadback_le fuel (.const t) Fin.elim0

theorem bohmReadback_observes {fuel : Nat} {t : Code} {args : List Code}
    (h : Within fuel t args) : Probe (.ofTerm (bohmReadback fuel t).compile) args := by
  have hd : Demand fuel t ((bohmReadback fuel t).denote Fin.elim0) :=
    normalReadback_demand fuel (.const t) Fin.elim0 Fin.elim0 (fun v => Fin.elim0 v)
  have he := hd.observe (Demand.list_refl (fuel - 1) args) h
  have hne : Behavior.ofCode ((Code.ofTerm (bohmReadback fuel t).compile).applyArgs args) ≠ ⊥ := by
    rw [Behavior.ofCode_applyArgs, code_compile_bohm, he]
    exact _root_.top_ne_bot
  exact (converges_applyArgs _ _).mp ((Behavior.converges_iff_ne_bot _).mpr hne)

/-- The previously isolated head-cover obligation is now proved. -/
theorem bohm_head_cover : BohmHeadCover := by
  intro t args hp
  obtain ⟨k, hk⟩ := hp
  obtain ⟨fuel, hfuel⟩ := hk.bounded
  obtain ⟨j, hj⟩ := bohmReadback_observes hfuel
  refine ⟨bohmReadback fuel t, bohmReadback_le fuel t, k + j, ?_⟩
  simpa only [List.append_assoc, List.replicate_append_replicate] using hj

theorem bohmApproximants_cover (t : Code) :
    ∀ args, Probe t args → ∃ u ∈ bohmApproximants t, Probe u args :=
  bohmApproximants_cover_of_head_cover bohm_head_cover t

/-- Every successful context observation is retained by a finite normal approximant. -/
theorem context_bohm_approx (t : Code) (c : Context) (h : Converges (c.fill t)) :
    ∃ b : Bohm 0, b.denote Fin.elim0 ≤ Behavior.ofCode t ∧
      Converges (c.fill (.ofTerm b.compile)) :=
  context_bohm_approx_of_head_cover bohm_head_cover t c h

/-- Finite normal approximants determine the observational order. -/
theorem bohm_density (t u : Code)
    (h : ∀ b : Bohm 0, b.denote Fin.elim0 ≤ Behavior.ofCode t →
      b.denote Fin.elim0 ≤ Behavior.ofCode u) : Less t u :=
  bohm_density_of_head_cover bohm_head_cover t u h

end Hstar.Observation
