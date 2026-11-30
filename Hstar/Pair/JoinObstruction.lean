module

public import Hstar.Constants
public import Hstar.LeastFixedPoint
public import Mathlib.Tactic.ToAdditive
import Hstar.Pair.Approximation
import Hstar.Pair.Enumeration

/-!
# Two obstacles to naive pair decomposition

Even admissible pairs with a shared section do not distribute over joins
of retractions. A nonlinear retraction can also have two admissible sections
with no common admissible upper bound. These are obstacles to particular
proof strategies, not counterexamples to A definability.
-/

@[expose] public section

namespace Hstar

def Term.bottomProbe (m : Term) : Term :=
  Expr.close (Expr.abstract (.app (.app (.var none) (.const m)) (.const .bottom)))

namespace Observation.Behavior

def crossProbeLeft : Behavior := Algebra.denote (.bottomProbe .k)
def crossProbeRight : Behavior := Algebra.denote (.bottomProbe (.app .k .identity))
def selfApply : Behavior := Algebra.denote .selfApply

theorem bottomProbe_apply (m : Term) (f : Behavior) :
    app (Algebra.denote (.bottomProbe m)) f = app (app f (Algebra.denote m)) ⊥ := by
  change Algebra.app (Algebra.denote (.bottomProbe m)) f = _
  simp only [Term.bottomProbe, Algebra.closed_abstract_apply, Algebra.eval, Algebra.extend,
    denote_bottom]
  rfl

theorem selfApply_apply (f : Behavior) : app selfApply f = app f f := by
  change Algebra.app (Algebra.app (Algebra.denote .w) (Algebra.denote .identity)) f = _
  simp only [Algebra.w_apply, Algebra.identity_apply]
  rfl

theorem crossProbeLeft_self : app crossProbeLeft crossProbeLeft = ⊥ := by
  rw [crossProbeLeft, bottomProbe_apply, bottomProbe_apply, k_apply, k_bot]

theorem crossProbeRight_self : app crossProbeRight crossProbeRight = ⊥ := by
  rw [crossProbeRight, bottomProbe_apply, bottomProbe_apply]
  change app (app (app (app (Algebra.denote .k) (Algebra.denote .identity))
    (app (Algebra.denote .k) (Algebra.denote .identity))) ⊥) ⊥ = ⊥
  rw [k_apply, identity_apply, bot_apply]

theorem crossProbe_cross : app crossProbeLeft crossProbeRight = Algebra.denote .identity := by
  rw [crossProbeLeft, bottomProbe_apply, crossProbeRight, bottomProbe_apply, k_apply]
  change app (app (Algebra.denote .k) (Algebra.denote .identity)) ⊥ = Algebra.denote .identity
  exact k_apply _ _

theorem identity_ne_bot : (Algebra.denote (.identity : Term) : Behavior) ≠ ⊥ := by
  intro h
  have he := congrArg (fun f : Behavior => app f ⊤) h
  rw [identity_apply, bot_apply] at he
  exact _root_.top_ne_bot he

theorem selfApply_join_ne_bot : app selfApply (crossProbeLeft ⊔ crossProbeRight) ≠ ⊥ := by
  intro h
  have hcross : Algebra.denote (.identity : Term) ≤
      app selfApply (crossProbeLeft ⊔ crossProbeRight) := by
    rw [selfApply_apply, ← crossProbe_cross]
    exact app_mono le_sup_left le_sup_right
  exact identity_ne_bot ((hcross.trans_eq h).antisymm _root_.bot_le)

theorem admissible_constant_iff (r x : Behavior) :
    Algebra.Admissible r (app (Algebra.denote .k) x) ↔ app r x = ⊥ := by
  rw [Algebra.admissible_iff]
  change (∀ y, app r (app (app (Algebra.denote .k) x) y) ≤ y) ↔ _
  simp only [k_apply]
  constructor
  · intro h
    exact (h ⊥).antisymm _root_.bot_le
  · intro h y
    rw [h]
    exact _root_.bot_le

theorem selfApply_left_section :
    Algebra.Admissible selfApply (app (Algebra.denote .k) crossProbeLeft) := by
  rw [admissible_constant_iff, selfApply_apply, crossProbeLeft_self]

theorem selfApply_right_section :
    Algebra.Admissible selfApply (app (Algebra.denote .k) crossProbeRight) := by
  rw [admissible_constant_iff, selfApply_apply, crossProbeRight_self]

/-- There is no common admissible upper section for these two sections of self-application. -/
theorem selfApply_sections_no_upper : ¬ ∃ t : Behavior,
    Algebra.Admissible selfApply t ∧
      app (Algebra.denote .k) crossProbeLeft ≤ t ∧
      app (Algebra.denote .k) crossProbeRight ≤ t := by
  rintro ⟨t, hadm, hl, hr⟩
  have hl' := app_mono hl (le_rfl : (⊥ : Behavior) ≤ ⊥)
  have hr' := app_mono hr (le_rfl : (⊥ : Behavior) ≤ ⊥)
  rw [k_apply] at hl' hr'
  have hbound := (Algebra.admissible_iff selfApply t).mp hadm ⊥
  have hzero : app selfApply (crossProbeLeft ⊔ crossProbeRight) = ⊥ :=
    ((app_mono le_rfl (sup_le hl' hr')).trans hbound).antisymm _root_.bot_le
  exact selfApply_join_ne_bot hzero

def diagonalPairTest : Behavior :=
  Algebra.denote (Expr.close (Expr.abstract (Expr.abstract
    (.app (.var (some none)) (.var (some none))))))

theorem diagonalPairTest_apply (r t : Behavior) : app (app diagonalPairTest r) t = app r r :=
  Algebra.closed_abstract_apply_two _ r t

/-- The natural pair/join inequality fails even when the section is shared. -/
theorem pair_sup_left_not_le (t : Behavior) :
    ¬ Algebra.pair (crossProbeLeft ⊔ crossProbeRight) t ≤
      Algebra.pair crossProbeLeft t ⊔ Algebra.pair crossProbeRight t := by
  intro h
  have he := app_mono h (le_rfl : diagonalPairTest ≤ diagonalPairTest)
  rw [pair_apply, sup_app, pair_apply, pair_apply, diagonalPairTest_apply,
    diagonalPairTest_apply, diagonalPairTest_apply, crossProbeLeft_self,
    crossProbeRight_self, sup_idem] at he
  apply selfApply_join_ne_bot
  rw [selfApply_apply]
  exact he.antisymm _root_.bot_le

theorem crossProbeLeft_strict : app crossProbeLeft ⊥ = ⊥ := by
  rw [crossProbeLeft, bottomProbe_apply, bot_apply, bot_apply]

theorem crossProbeRight_strict : app crossProbeRight ⊥ = ⊥ := by
  rw [crossProbeRight, bottomProbe_apply, bot_apply, bot_apply]

/-- The Church-pair join counterexample occurs inside the admissible family. -/
theorem admissible_pair_sup_counterexample :
    Algebra.Admissible crossProbeLeft ⊥ ∧ Algebra.Admissible crossProbeRight ⊥ ∧
      Algebra.Admissible (crossProbeLeft ⊔ crossProbeRight) ⊥ ∧
      ¬ Algebra.pair (crossProbeLeft ⊔ crossProbeRight) (⊥ : Behavior) ≤
        Algebra.pair crossProbeLeft ⊥ ⊔ Algebra.pair crossProbeRight ⊥ := by
  have hl : Algebra.Admissible crossProbeLeft ⊥ := by
    apply (Algebra.admissible_iff _ _).mpr
    intro x
    change app crossProbeLeft (app ⊥ x) ≤ x
    rw [bot_apply, crossProbeLeft_strict]
    exact _root_.bot_le
  have hr : Algebra.Admissible crossProbeRight ⊥ := by
    apply (Algebra.admissible_iff _ _).mpr
    intro x
    change app crossProbeRight (app ⊥ x) ≤ x
    rw [bot_apply, crossProbeRight_strict]
    exact _root_.bot_le
  exact ⟨hl, hr, (Algebra.admissible_sup_left _ _ _).mpr ⟨hl, hr⟩, pair_sup_left_not_le ⊥⟩

end Observation.Behavior
end Hstar
