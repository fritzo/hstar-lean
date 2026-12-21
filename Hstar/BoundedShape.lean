module

public import Hstar.FiniteShape
public import Hstar.TestableNat
import Hstar.NatDegree
import Hstar.FiniteSelection

/-!
# Types admitting bounded exact selection on finite inputs

The arrow rule only requires a finite range for its domain. Codomains
and data fields may contain arbitrary Scott naturals.
-/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable

inductive BoundedShape where
  | finite (a : FiniteShape)
  | nat
  | prod (a b : BoundedShape)
  | sum (a b : BoundedShape)
  | maybe (a : BoundedShape)
  | arrow (a : FiniteShape) (b : BoundedShape)

namespace BoundedShape

noncomputable def cast : BoundedShape → Behavior
  | .finite a => a.cast
  | .nat => natType
  | .prod a b => prodType a.cast b.cast
  | .sum a b => sumType a.cast b.cast
  | .maybe a => maybeType a.cast
  | .arrow a b => TypeConstruction.arrow a.cast b.cast

def width : BoundedShape → Nat
  | .finite a => a.width
  | .nat => 2
  | .prod a b => max 1 (a.width + b.width)
  | .sum a b => max 2 (max a.width b.width)
  | .maybe a => max 2 a.width
  | .arrow a b => a.rangeBound * b.width

theorem sound (s : BoundedShape) : IsClosure s.cast ∧ FiniteSelection s.width s.cast := by
  induction s with
  | finite a => exact ⟨a.sound.closed, a.sound.selection.finite a.sound.closed⟩
  | nat => exact ⟨natType_isClosure, natType_finite⟩
  | prod _ _ ha hb => exact ⟨closure_intersection _ _, ha.2.prod hb.2 ha.1 hb.1⟩
  | sum _ _ ha hb => exact ⟨closure_intersection _ _, ha.2.sum hb.2 ha.1 hb.1⟩
  | maybe _ ha => exact ⟨closure_intersection _ _, ha.2.maybe ha.1⟩
  | arrow a b hb =>
    obtain ⟨xs, hx, hx'⟩ := a.sound.range
    exact ⟨a.sound.closed.arrow hb.1,
      (hb.2.arrow a.sound.closed hb.1 xs hx').mono (Nat.mul_le_mul_right _ hx)⟩

theorem comparison (s : BoundedShape) (f g z : Behavior) :
    app f (app s.cast (app Behavior.aConstructor g)) ≤ z ↔
      ∀ t : Finset JoinDegree.Instance, t.card ≤ s.width →
        app f (app s.cast (t.sup (JoinDegree.callback g))) ≤ z := by
  simpa only [Behavior.comp_apply] using (s.sound.2.degree f).aConstructor_iff g z

end BoundedShape
end Hstar.TypeConstruction
