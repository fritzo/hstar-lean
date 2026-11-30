module

public import Hstar.ProjectionNormalForms
public import Hstar.ConjugationCompleteness
public import Hstar.Mask.Rank
import Hstar.Mask.Density

/-!
# Effective finite normal forms for the masked components

The same hereditary masks used in the context-density theorem act by a
terminating operation on finite normal syntax. Each field has a finite
normal form, and the pair retains every source observation at sufficient
depth. No normalization of their composite is claimed.
-/

@[expose] public section

namespace Hstar

def EtaProjection.etaMask : Nat → EtaProjection
  | 0 => .arrow .bot .identity
  | n + 1 => .arrow (etaMask n) (etaMask n)

theorem EtaProjection.denote_etaMask (n : Nat) :
    (etaMask n).denote = Observation.Behavior.etaMask n := by
  induction n with
  | zero =>
    apply Observation.Behavior.ext
    intro f
    apply Observation.Behavior.ext
    intro x
    change Observation.Behavior.app
        (Observation.Behavior.app
          (Observation.Behavior.projectionArrow ⊥ (Algebra.denote .identity)) f) x =
      Observation.Behavior.app
        (Observation.Behavior.app (Observation.Behavior.constantMaskPair 1).2 f) x
    rw [Observation.Behavior.projectionArrow_apply, Observation.Behavior.bot_apply,
      Observation.Behavior.identity_apply, Observation.Behavior.constantMaskPair_section_succ]
    exact (Observation.Behavior.identity_apply _).symm
  | succ n ih =>
    change Observation.Behavior.projectionArrow (etaMask n).denote (etaMask n).denote = _
    rw [ih]
    rfl

def Bohm.etaMask {n : Nat} (depth : Nat) (t : Bohm n) : Bohm n :=
  (EtaProjection.etaMask depth).normalizer.cut t

theorem Bohm.denote_etaMask {n : Nat} (depth : Nat) (t : Bohm n)
    (env : Fin n → Observation.Behavior) :
    (t.etaMask depth).denote env =
      Observation.Behavior.app (Observation.Behavior.etaMask depth) (t.denote env) := by
  rw [Bohm.etaMask, (EtaProjection.etaMask depth).normalizer.cut_correct,
    EtaProjection.denote_etaMask]

namespace Observation.Behavior

theorem masked_normal_pair_admissible {r sec : Bohm 0}
    (h : Algebra.Admissible (r.denote Fin.elim0) (sec.denote Fin.elim0)) (depth : Nat) :
    Algebra.Admissible ((r.etaMask depth).denote Fin.elim0)
      ((sec.etaMask depth).denote Fin.elim0) := by
  rw [Bohm.denote_etaMask, Bohm.denote_etaMask]
  exact etaMask_pair_admissible depth h

/-- The normal-form procedure uses the same depth for both fields and
retains a whole context, including all repeated occurrences of the pair. -/
theorem masked_normal_pair_context (r sec : Bohm 0) (c : Context)
    (h : c.act (Algebra.pair (r.denote Fin.elim0) (sec.denote Fin.elim0)) ≠ ⊥) :
    ∃ N : Nat, ∀ depth, N ≤ depth →
      c.act (Algebra.pair ((r.etaMask depth).denote Fin.elim0)
        ((sec.etaMask depth).denote Fin.elim0)) ≠ ⊥ := by
  simpa only [Bohm.denote_etaMask] using etaMask_pair_context c h

end Observation.Behavior
end Hstar
