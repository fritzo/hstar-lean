module

public import Hstar.GeneratedPairs
import Hstar.Semi.Separation

/-!
# The self-application / constant-section stress case

The finite normal pair (δ,K δ), with δ x = x x, is admissible because
δ δ = BOT. A callback using both components succeeds on this pair, and
an explicit old generated conjugation witnesses the same callback with
result TOP. No decision procedure for self-divergence is assumed.
-/

@[expose] public section

set_option maxRecDepth 2000

namespace Hstar.Observation.Behavior

open scoped Algebra

def diagonal : Behavior := Algebra.denote .selfApply

theorem diagonal_apply (x : Behavior) : app diagonal x = app x x := by
  change Algebra.denote .w ⬝ Algebra.denote .identity ⬝ x = x ⬝ x
  rw [Algebra.w_apply, Algebra.identity_apply]

theorem diagonal_self : app diagonal diagonal = ⊥ := by
  have hh : fixed (Algebra.denote .identity) = app diagonal diagonal := by
    rw [fixed, selfApply_eq, primitive_b_eq]
    change app diagonal (Algebra.comp (Algebra.denote .identity) diagonal) = _
    rw [Algebra.identity_comp]
  rw [← hh]
  apply le_antisymm
  · apply fixed_le
    rw [identity_apply]
  · exact _root_.bot_le

/-- The colleague's stress family is admissible under precisely its stated
negative premise; the premise is retained rather than treated as decidable. -/
theorem diagonal_constant_admissible (p : Behavior) (hp : app p p = ⊥) :
    Algebra.Admissible diagonal (app (Algebra.denote .k) p) := by
  apply (Algebra.admissible_iff _ _).mpr
  intro x
  change app diagonal (app (app (Algebra.denote .k) p) x) ≤ x
  rw [k_apply, diagonal_apply, hp]
  exact _root_.bot_le

theorem diagonal_constant_admissible_iff (p : Behavior) :
    Algebra.Admissible diagonal (app (Algebra.denote .k) p) ↔ app p p = ⊥ := by
  constructor
  · intro h
    have hh := (Algebra.admissible_iff _ _).mp h ⊥
    change app diagonal (app (app (Algebra.denote .k) p) ⊥) ≤ ⊥ at hh
    rw [k_apply, diagonal_apply] at hh
    exact hh.antisymm _root_.bot_le
  · exact diagonal_constant_admissible p

theorem diagonal_diagonal_admissible :
    Algebra.Admissible diagonal (app (Algebra.denote .k) diagonal) :=
  diagonal_constant_admissible diagonal diagonal_self

def diagonalProbe (r s : Behavior) : Behavior :=
  app r (app (app (Algebra.denote .cb) (Algebra.denote .k)) (app s ⊥))

theorem diagonalProbe_source :
    diagonalProbe diagonal (app (Algebra.denote .k) diagonal) = Algebra.denote .identity := by
  have hh : app (app (Algebra.denote .cb) (Algebra.denote .k)) diagonal =
      Algebra.denote .identity := by
    apply ext
    intro x
    change Algebra.denote .cb ⬝ Algebra.denote .k ⬝ diagonal ⬝ x = _
    rw [Algebra.cb_apply]
    change app diagonal (app (Algebra.denote .k) x) = _
    rw [diagonal_apply, k_apply, identity_apply]
  rw [diagonalProbe, k_apply, hh, diagonal_apply, identity_apply]

private theorem raise_clash_explicit : GeneratedClash raise := by
  have hh : pairConjugate (push, pull) raise = pull := by
    apply ext
    intro x
    rw [pairConjugate, comp_apply, comp_apply, push_apply]
    exact k_apply _ _
  refine ⟨composePair (lower, raise) (push, pull),
    lower_raise_generated.comp push_pull_generated, ?_⟩
  rw [pairConjugate_comp, hh]
  apply ext
  intro x
  rw [pairConjugate, comp_apply, comp_apply, lower_pull, top_apply]

/-- A generated pair retains this genuinely nonlinear source observation. -/
theorem diagonalProbe_generated_witness :
    ∃ p : PairData, GeneratedPair p ∧ diagonalProbe p.1 p.2 = ⊤ := by
  obtain ⟨p, hp, he⟩ := raise_clash_explicit.pre
  refine ⟨p, hp, ?_⟩
  have hh := congrArg (fun u : Behavior => app u ⊥) he
  rw [pairConjugate, comp_apply, comp_apply, top_apply] at hh
  exact hh

end Hstar.Observation.Behavior
