module

public import Hstar.TypeClosure
public import Hstar.JoinDegree
import Hstar.JoinDegreeCalculus

/-!
# Degree of the arrow cast

A failed comparison of functions can be witnessed at one argument.
In the reverse direction, evaluating at a fixed argument is strict,
additive and surjective.
-/

@[expose] public section

namespace Hstar.Observation.Behavior.JoinDegree

open TypeConstruction

variable {k : Nat} {f : Behavior}

theorem evalAt_degree (x : Behavior) : JoinDegree 1 (evalAt x) := by
  apply (joinDegree_one_iff _).mpr
  intro u v
  rw [evalAt_apply, evalAt_apply, evalAt_apply, sup_app]

theorem pointwise_iff :
    JoinDegree k f ↔ ∀ x, JoinDegree k (Algebra.comp (evalAt x) f) := by
  constructor
  · intro h x
    simpa only [one_mul] using (evalAt_degree x).comp h
  intro h s z hn
  obtain ⟨x, hx⟩ : ∃ x, ¬ app (app f (s.sup id)) x ≤ app z x := by
    by_contra! he
    exact hn (le_of_app_le he)
  obtain ⟨t, ht, hc, he⟩ := h x s (app z x) (by rwa [Behavior.comp_apply, evalAt_apply])
  rw [Behavior.comp_apply, evalAt_apply] at he
  exact ⟨t, ht, hc, fun hl => he (app_mono hl le_rfl)⟩

theorem comp_evalAt_iff (x : Behavior) :
    JoinDegree k (Algebra.comp f (evalAt x)) ↔ JoinDegree k f := by
  refine comp_surjective_iff ((joinDegree_one_iff _).mp (evalAt_degree x)) ?_ ?_
  · rw [evalAt_apply, bot_apply]
  · intro y
    exact ⟨app (Algebra.denote .k) y, by rw [evalAt_apply, k_apply]⟩

theorem arrow_iff (a b : Behavior) :
    JoinDegree k (arrow a b) ↔ JoinDegree k b := by
  have he (x : Behavior) :
      Algebra.comp (evalAt x) (arrow a b) = Algebra.comp b (evalAt (app a x)) := by
    apply Behavior.ext
    intro y
    rw [Behavior.comp_apply, evalAt_apply, arrow_apply, Behavior.comp_apply, evalAt_apply]
  rw [pointwise_iff]
  exact ⟨fun h => (comp_evalAt_iff (app a ⊥)).mp ((he ⊥) ▸ h ⊥),
    fun h x => by rw [he, comp_evalAt_iff]; exact h⟩

end Hstar.Observation.Behavior.JoinDegree
