module

public import Hstar.WrappedArityClashes
public import Hstar.NonlinearReconstruction
public import Hstar.PairJoinObstruction

/-!
# A balanced callback cannot always be reconstructed by post lifting

The finite callback R (λx. S x x) K I BOT succeeds on the exact pair
(δ,K), but fails on every post lift of an exact pair. It is covered by
the old (lower,K) seed. This refutes a restricted witness-lifting rule,
not completeness of the candidate or definability of A.
-/

@[expose] public section

namespace Hstar.Observation.Behavior

def balancedBody (sec : Behavior) : Behavior :=
  app (app (Algebra.denote .s) sec) (Algebra.denote .identity)

theorem balancedBody_apply (sec x : Behavior) :
    app (balancedBody sec) x = app (app sec x) x := by
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .s) sec)
    (Algebra.denote .identity)) x = _
  rw [Algebra.s_apply]
  change app (app sec x) (app (Algebra.denote .identity) x) = _
  rw [identity_apply]

theorem balancedBody_raise : balancedBody raise = Algebra.denote .identity := by
  apply ext
  intro x
  rw [balancedBody_apply, identity_apply]
  exact k_apply _ _

def balancedCallback (r sec : Behavior) : Behavior :=
  applyList (app r (balancedBody sec)) [Algebra.denote .k, Algebra.denote .identity, ⊥]

theorem diagonal_raise_exact : Algebra.comp diagonal raise = Algebra.denote .identity := by
  apply ext
  intro x
  rw [comp_apply, diagonal_apply, identity_apply]
  exact k_apply _ _

theorem balancedCallback_source :
    balancedCallback diagonal raise = Algebra.denote .identity := by
  rw [balancedCallback, balancedBody_raise, diagonal_apply, identity_apply]
  simp only [applyList, identity_apply, k_apply]

theorem balancedBody_post_roundtrip (p : PairData)
    (he : Algebra.comp p.1 p.2 = Algebra.denote .identity) :
    app (postPair p).1 (balancedBody (postPair p).2) = diagonal := by
  apply ext
  intro x
  change app (app (app (Algebra.denote .b) p.1) (balancedBody (postPair p).2)) x = _
  rw [show app (app (app (Algebra.denote .b) p.1) (balancedBody (postPair p).2)) x =
    app p.1 (app (balancedBody (postPair p).2) x) from Algebra.b_apply _ _ _]
  rw [balancedBody_apply]
  have hs : app (app (postPair p).2 x) x = app p.2 (app x x) := Algebra.b_apply _ _ _
  rw [hs, diagonal_apply]
  have hc := congrArg (fun f : Behavior => app f (app x x)) he
  simpa only [comp_apply, identity_apply] using hc

theorem balancedCallback_post_bot (p : PairData)
    (he : Algebra.comp p.1 p.2 = Algebra.denote .identity) :
    balancedCallback (postPair p).1 (postPair p).2 = ⊥ := by
  rw [balancedCallback, balancedBody_post_roundtrip p he]
  simp only [applyList, diagonal_apply, k_apply, k_bot]

theorem balancedCallback_old_witness : balancedCallback lower raise = ⊤ := by
  rw [balancedCallback, balancedBody_raise, lower_apply, identity_apply, applyList_top]

/-- The source is exact, all exact post lifts fail, and an old generated
seed nevertheless passes. Balanced reconstruction must allow other shapes. -/
theorem balanced_post_lifting_obstruction :
    Algebra.Admissible diagonal raise ∧ balancedCallback diagonal raise ≠ ⊥ ∧
      (∀ p : PairData, Algebra.comp p.1 p.2 = Algebra.denote .identity →
        balancedCallback (postPair p).1 (postPair p).2 = ⊥) ∧
      balancedCallback lower raise = ⊤ := by
  exact ⟨diagonal_raise_exact.le, balancedCallback_source ▸ identity_ne_bot,
    balancedCallback_post_bot, balancedCallback_old_witness⟩

end Hstar.Observation.Behavior
