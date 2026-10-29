module

public import Hstar.Bohm
public import Hstar.ObservationContinuity

/-!
# Reducing observational Böhm approximation to head observations

Finite normal approximants form a directed family because their grammar
allows joins throughout. Context continuity lifts a head-profile cover to
approximation in every context. The head-cover property is defined here as
an explicit outstanding proposition, not assumed as an axiom or proved.
-/

@[expose] public section

namespace Hstar.Observation

/-- Codes equivalent to finite normal approximants below t. -/
def bohmApproximants (t : Code) : Set Code :=
  {u | ∃ b : Bohm 0, Behavior.ofCode u = b.denote Fin.elim0 ∧
    Behavior.ofCode u ≤ Behavior.ofCode t}

theorem bohmApproximants_nonempty (t : Code) : (bohmApproximants t).Nonempty := by
  refine ⟨.bot, .bot, ?_, _root_.bot_le⟩
  exact (Bohm.denote_bot Fin.elim0).symm

theorem bohmApproximants_directed (t : Code) :
    ∀ u ∈ bohmApproximants t, ∀ v ∈ bohmApproximants t,
      ∃ w ∈ bohmApproximants t, Less u w ∧ Less v w := by
  rintro u ⟨bu, hu, hule⟩ v ⟨bv, hv, hvle⟩
  refine ⟨.join u v, ⟨.join bu bv, ?_, ?_⟩, join_left u v, join_right u v⟩
  · rw [← Behavior.sup_ofCode, hu, hv, Bohm.denote_join]
  · change Behavior.ofCode u ⊔ Behavior.ofCode v ≤ Behavior.ofCode t
    exact sup_le hule hvle

theorem code_compile_bohm (b : Bohm 0) :
    Behavior.ofCode (.ofTerm b.compile) = b.denote Fin.elim0 :=
  (Behavior.denote_eq b.compile).symm.trans b.denote_compile

/-- The remaining head-approximation obligation. No witness is asserted here. -/
def BohmHeadCover : Prop := ∀ (t : Code) (args : List Code), Probe t args →
  ∃ b : Bohm 0, b.denote Fin.elim0 ≤ Behavior.ofCode t ∧ Probe (.ofTerm b.compile) args

theorem bohmApproximants_cover_of_head_cover (headCover : BohmHeadCover) (t : Code) :
    ∀ args, Probe t args → ∃ u ∈ bohmApproximants t, Probe u args := by
  intro args ht
  obtain ⟨b, hb, hobs⟩ := headCover t args ht
  refine ⟨.ofTerm b.compile, ⟨b, code_compile_bohm b, ?_⟩, hobs⟩
  rw [code_compile_bohm]
  exact hb

/-- Full contextual approximation follows from the head-cover obligation. -/
theorem context_bohm_approx_of_head_cover (headCover : BohmHeadCover)
    (t : Code) (c : Context) (h : Converges (c.fill t)) :
    ∃ b : Bohm 0, b.denote Fin.elim0 ≤ Behavior.ofCode t ∧
      Converges (c.fill (.ofTerm b.compile)) := by
  obtain ⟨u, ⟨b, hu, hut⟩, hobs⟩ := context_profile_cover
    (bohmApproximants_nonempty t) (bohmApproximants_directed t)
    (bohmApproximants_cover_of_head_cover headCover t) c h
  have he : Equiv u (.ofTerm b.compile) :=
    Behavior.equiv_of_eq (hu.trans (code_compile_bohm b).symm)
  exact ⟨b, hu ▸ hut, he.1 c hobs⟩

/-- Observational order density, conditional only on the explicit head-cover lemma. -/
theorem bohm_density_of_head_cover (headCover : BohmHeadCover) (t u : Code)
    (h : ∀ b : Bohm 0, b.denote Fin.elim0 ≤ Behavior.ofCode t →
      b.denote Fin.elim0 ≤ Behavior.ofCode u) : Less t u := by
  intro c hc
  obtain ⟨b, hb, hbc⟩ := context_bohm_approx_of_head_cover headCover t c hc
  have hbu : Less (.ofTerm b.compile) u := by
    change Behavior.ofCode (.ofTerm b.compile) ≤ Behavior.ofCode u
    rw [code_compile_bohm]
    exact h b hb
  exact hbu c hbc

end Hstar.Observation
