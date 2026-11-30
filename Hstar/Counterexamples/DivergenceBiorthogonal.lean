module

public import Hstar.ConjugationCompleteness
public import Hstar.TypeClosure
import Hstar.CastComposition

/-!
# Divergence biorthogonality does not characterize closure ranges

The divergence polar of a set S consists of contexts diverging on every
member of S. Its biorthogonal consists of values diverging in all those
contexts. Divergence means that the resulting behavior is bottom.
Every closure fixes top, so its range's divergence biorthogonal is the
entire behavior space. Equality with its range holds only for identity.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

/-- Double polarity using divergence of arbitrary program contexts. -/
def divergenceBiorthogonal (s : Set Behavior) : Set Behavior :=
  {x | ∀ c : Context, (∀ y ∈ s, c.act y = ⊥) → c.act x = ⊥}

theorem subset_divergenceBiorthogonal (s : Set Behavior) :
    s ⊆ divergenceBiorthogonal s := by
  intro x hx c hc
  exact hc x hx

theorem divergenceBiorthogonal_lower {s : Set Behavior} {x y : Behavior}
    (hxy : x ≤ y) (hy : y ∈ divergenceBiorthogonal s) :
    x ∈ divergenceBiorthogonal s := by
  intro c hc
  exact ((c.act_mono hxy).trans_eq (hy c hc)).antisymm _root_.bot_le

theorem divergenceBiorthogonal_eq_univ_of_top_mem {s : Set Behavior} (hs : ⊤ ∈ s) :
    divergenceBiorthogonal s = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact divergenceBiorthogonal_lower _root_.le_top (subset_divergenceBiorthogonal s hs)

end Hstar.Observation.Behavior

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior

theorem IsClosure.range_divergenceBiorthogonal {t : Behavior} (ht : IsClosure t) :
    divergenceBiorthogonal (Set.range (app t)) = Set.univ :=
  divergenceBiorthogonal_eq_univ_of_top_mem ⟨⊤, ht.top_fixed⟩

theorem IsClosure.range_eq_divergenceBiorthogonal_iff {t : Behavior} (ht : IsClosure t) :
    Set.range (app t) = divergenceBiorthogonal (Set.range (app t)) ↔
      t = Algebra.denote .identity := by
  rw [ht.range_divergenceBiorthogonal]
  constructor
  · intro h
    apply Observation.Behavior.ext
    intro x
    have hx : x ∈ Set.range (app t) := h.symm ▸ Set.mem_univ x
    rw [Observation.Behavior.identity_apply]
    exact ht.mem_range_iff.mp hx
  · rintro rfl
    apply Set.eq_univ_of_forall
    intro x
    exact ⟨x, Observation.Behavior.identity_apply x⟩

/-- TOP is an explicit finite definable closure refuting C6.1. -/
theorem top_range_not_divergenceBiorthogonal :
    IsClosure (⊤ : Behavior) ∧ Set.range (app (⊤ : Behavior)) ≠
      divergenceBiorthogonal (Set.range (app (⊤ : Behavior))) := by
  have ht : IsClosure (⊤ : Behavior) := by
    apply isClosure_of_extensive_idempotent
    · intro x
      rw [top_apply]
      exact _root_.le_top
    · intro x
      rw [top_apply, top_apply]
  refine ⟨ht, ?_⟩
  intro h
  have hb : (⊥ : Behavior) ∈ Set.range (app (⊤ : Behavior)) := by
    rw [h, ht.range_divergenceBiorthogonal]
    exact Set.mem_univ _
  obtain ⟨x, hx⟩ := hb
  rw [top_apply] at hx
  exact _root_.top_ne_bot hx

end Hstar.TypeConstruction
