module

public import Hstar.PolynomialTypes
import Hstar.PolynomialErasure
public import Hstar.AApplications
public import Hstar.AlgebraicCasts
import Hstar.AReduction
import Hstar.AlgebraicTypes
import Hstar.JoinContinuity

/-!
# Join-preserving functions commute with A

All statements concern concrete contextual behaviors. Binary join
preservation suffices: admissible pairs are nonempty, and finite joins of
instances combine the demands of an observation. In contrast, arbitrary
argument contexts do not commute with A (`aBind_duplicate_strict`).
-/

@[expose] public section

namespace Hstar.Observation.Behavior

/-- A join-preserving function commutes with the type constructor A. -/
theorem aBind_preservesJoin_comm (f g k : Behavior) (hg : PreservesJoin g)
    (hk : ∀ r s, app (app k r) s = app g (app (app f r) s)) :
    app g (app aConstructor f) = app aConstructor k := by
  apply le_antisymm
  · apply hg.app_le_of_trace_cover
    · refine ⟨app (app f (Algebra.denote .identity)) (Algebra.denote .identity), ?_⟩
      rw [← hk]
      exact aBind_instance_le k [] Algebra.admissible_identity
    · intro args ha
      obtain ⟨r, s, hadm, ha⟩ := (aConstructor_callback_trace_iff f args).mp ha
      refine ⟨app (app f r) s, ha, ?_⟩
      rw [← hk]
      exact aBind_instance_le k [] hadm
  · apply (aConstructor_head_le_iff k [] _).mpr
    intro r s hadm
    change app (app k r) s ≤ _
    rw [hk]
    exact app_mono le_rfl (aBind_instance_le f [] hadm)

/-- Every raw cast for a finite Church polynomial signature commutes with A. -/
theorem aBind_polynomial_comm {m : Nat} (arity : Fin m → Nat) (f k : Behavior)
    (hk : ∀ r s, app (app k r) s = app (Polynomial.raw arity) (app (app f r) s)) :
    app (Polynomial.raw arity) (app aConstructor f) = app aConstructor k :=
  aBind_preservesJoin_comm f _ k (Polynomial.raw_preservesJoin arity) hk

/-- The same binder law for any cast implementing the polynomial interface. -/
theorem aBind_cast_comm {m : Nat} {arity : Fin m → Nat} (cast : Polynomial.Cast arity)
    (f k : Behavior)
    (hk : ∀ r s, app (app k r) s = app cast.raw (app (app f r) s)) :
    app cast.raw (app aConstructor f) = app aConstructor k :=
  aBind_preservesJoin_comm f _ k cast.preservesJoin_all hk

/-- The pairing callback is an identity for A. -/
theorem aBind_pair : app aConstructor (Algebra.denote .pair) = aConstructor := by
  apply ext
  intro f
  exact aBind_head (Algebra.denote .pair) f f (fun r s => (pair_apply r s f).symm)

/-- A itself is an inhabitant of the raw product cast. -/
theorem rawProod_aConstructor : app rawProod aConstructor = aConstructor := by
  let k := app (app (Algebra.denote .b) (app (Algebra.denote .b) rawProod))
    (Algebra.denote .pair)
  have hk (r s : Behavior) : app (app k r) s = app rawProod (Algebra.pair r s) :=
    doublePost_apply rawProod (Algebra.denote .pair) r s
  rw [← aBind_pair, aBind_preservesJoin_comm (Algebra.denote .pair) rawProod k
    rawProod_preservesJoin]
  · have he : k = Algebra.denote .pair := by
      apply ext
      intro r
      apply ext
      intro s
      rw [hk, (ProodNatural.pair r s).fixed]
      rfl
    rw [he]
  · exact hk

end Hstar.Observation.Behavior
