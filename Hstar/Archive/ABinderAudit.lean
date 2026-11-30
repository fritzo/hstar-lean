module

import Hstar.Pair.JoinObstruction
public import Hstar.A.Applications
import Hstar.A.Reduction

/-!
# Independent binders commute; coherent rejection and raw recursion fail

The commutation contract uses a four-argument body m and callbacks for
each order. All parameters are concrete behaviors with finite SKJ
representatives. No application on arbitrary completed elements is used.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

/-- Fubini for two independent admissible-pair suprema. The callback
equations retain sharing within each pair, in either order. -/
theorem aBind_comm (m n f g : Behavior)
    (hf : ∀ r s, app (app f r) s = app aConstructor (app (app m r) s))
    (hg : ∀ t u, app (app g t) u = app aConstructor (app (app n t) u))
    (hmn : ∀ r s t u, app (app (app (app m r) s) t) u =
      app (app (app (app n t) u) r) s) :
    app aConstructor f = app aConstructor g := by
  have hle (m n f g : Behavior)
      (hf : ∀ r s, app (app f r) s = app aConstructor (app (app m r) s))
      (hg : ∀ t u, app (app g t) u = app aConstructor (app (app n t) u))
      (hmn : ∀ r s t u, app (app (app (app m r) s) t) u =
        app (app (app (app n t) u) r) s) :
      app aConstructor f ≤ app aConstructor g := by
    apply (aConstructor_head_le_iff f [] _).mpr
    intro r s hrs
    change app (app f r) s ≤ _
    rw [hf]
    apply (aConstructor_head_le_iff _ [] _).mpr
    intro t u htu
    change app (app (app (app m r) s) t) u ≤ _
    rw [hmn]
    have h := aBind_instance_le g [] htu
    change app (app g t) u ≤ _ at h
    rw [hg] at h
    exact (aBind_instance_le (app (app n t) u) [] hrs).trans h
  exact (hle m n f g hf hg hmn).antisymm
    (hle n m g f hg hf (fun t u r s => (hmn r s t u).symm))

/-- Two errors may have separate TOP witnesses without a shared one. -/
theorem coherent_rejection_counterexample :
    (∃ r s : Behavior, Algebra.Admissible r s ∧ app r ⊤ = ⊤) ∧
    (∃ r s : Behavior, Algebra.Admissible r s ∧ app s ⊥ = ⊤) ∧
    ¬ ∃ r s : Behavior, Algebra.Admissible r s ∧ app r ⊤ = ⊤ ∧ app s ⊥ = ⊤ := by
  refine ⟨⟨div, ⊥, (Algebra.admissible_iff div ⊥).mpr (by
      intro x
      change app div (app (⊥ : Behavior) x) ≤ x
      rw [bot_apply, div_bot]
      exact _root_.bot_le), div_top⟩,
    ⟨⊥, ⊤, (Algebra.admissible_iff ⊥ ⊤).mpr (by
      intro x
      exact (bot_apply _).le.trans _root_.bot_le), top_apply _⟩, ?_⟩
  rintro ⟨r, s, hadm, hr, hs⟩
  have h := (Algebra.admissible_iff r s).mp hadm ⊥
  change app r (app s ⊥) ≤ ⊥ at h
  rw [hs, hr] at h
  exact _root_.top_ne_bot (h.antisymm _root_.bot_le)

/-- For the body M[a] = a, raw least recursion gives BOT but the proposed
inside-binder V expression, seeded at I, gives I. -/
theorem raw_recursion_inside_closure_counterexample :
    fixed (Algebra.denote .identity) = ⊥ ∧
    app (closure (Algebra.denote .identity)) (Algebra.denote .identity) =
      Algebra.denote .identity ∧
    fixed (Algebra.denote .identity) ≠
      app (closure (Algebra.denote .identity)) (Algebra.denote .identity) := by
  have hb : fixed (Algebra.denote .identity) = ⊥ :=
    (fixed_le (Observation.Behavior.identity_apply (⊥ : Behavior)).le).antisymm _root_.bot_le
  have hi := (closure_eq_iff (Algebra.denote .identity) (Algebra.denote .identity)).mpr
    (Observation.Behavior.identity_apply _).le
  refine ⟨hb, hi, ?_⟩
  rw [hb, hi]
  exact Ne.symm identity_ne_bot

end Hstar.Observation.Behavior
