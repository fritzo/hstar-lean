module

import Hstar.A.Reduction
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Set.Finite.Basic
public import Hstar.A.Eventual
public import Hstar.JoinDegreeCalculus
public import Hstar.TypeClosure
import Hstar.A.Transfer
import Hstar.Polynomial.FiniteWitness

/-! # Closure transfer with no finite attainment at bottom -/

@[expose] public section

namespace Hstar.Term

/-- Add one shared Church pair to the input. -/
def joinPairClosure : Term := Expr.closeFin
  ((.app (.const .j) (.app (.app (.const .pair) (.var 1)) (.var 0)) :
    Expr (Fin 2)).bindFin.bindFin)

end Hstar.Term

namespace Hstar.Observation.Behavior

open TypeConstruction JoinDegree

local notation "F" => (Algebra.denote Term.joinPairClosure : Behavior)

theorem joinPairClosure_apply (r s x : Behavior) :
    app (app (app F r) s) x = Algebra.pair r s ⊔ x := by
  simp only [Term.joinPairClosure, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  exact j_apply _ _

theorem joinPairClosure_instance (r s : Behavior) : IsClosure (app (app F r) s) := by
  apply isClosure_of_extensive_idempotent
  · intro x
    rw [joinPairClosure_apply]
    exact le_sup_right
  · intro x
    rw [joinPairClosure_apply, joinPairClosure_apply, ← sup_assoc, sup_idem]

theorem joinPairClosure_bind (x : Behavior) :
    app (app aConstructor F) x = aConstructor ⊔ x := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff F [x] _).mpr
    intro r s h
    simp only [applyList, joinPairClosure_apply]
    exact sup_le_sup (pair_le_aConstructor h) le_rfl
  have h (r s : Behavior) (hp : Algebra.Admissible r s) :
      Algebra.pair r s ⊔ x ≤ app (app aConstructor F) x := by
    rw [← joinPairClosure_apply]
    exact aBind_instance_le F [x] hp
  exact sup_le (aConstructor_le_of_pair_upper fun r s hp => le_sup_left.trans (h r s hp))
    (le_sup_right.trans (h _ _ Algebra.admissible_identity))

theorem joinPairClosure_isClosure : IsClosure (app aConstructor F) := by
  apply isClosure_of_extensive_idempotent
  · intro x
    rw [joinPairClosure_bind]
    exact le_sup_right
  · intro x
    rw [joinPairClosure_bind, joinPairClosure_bind, ← sup_assoc, sup_idem]

theorem joinPairClosure_no_finite (t : Finset Instance) :
    t.sup (fun p => app (callback F p) ⊥) ≠ app (app aConstructor F) ⊥ := by
  have he (p : Instance) : app (callback F p) ⊥ = pairValue p := by
    rw [callback, joinPairClosure_apply, sup_bot_eq, pairValue]
  simp only [he, joinPairClosure_bind, sup_bot_eq]
  intro h
  obtain ⟨n, ha, ht⟩ := aConstructor_no_finite t
  rw [h, ha] at ht
  exact _root_.top_ne_bot ht

theorem joinPairClosure_infinite_samples :
    (Set.range fun b => app (app (samplePair b) F) ⊥).Infinite := by
  classical
  intro h
  change (Set.range fun b => app (app (samplePair b) F) ⊥).Finite at h
  obtain ⟨b, hb⟩ := (aBind_eventually_apply_of_finite_image F ⊥ h.toFinset
    (fun b => h.mem_toFinset.mpr ⟨b, rfl⟩)).exists
  apply joinPairClosure_no_finite {⟨(_, _), widthPair_admissible (sampleWidth b)⟩}
  rw [Finset.sup_singleton]
  rw [samplePair, widthPair, pair_apply] at hb
  exact hb

end Hstar.Observation.Behavior
