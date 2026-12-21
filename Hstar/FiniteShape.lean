module

public import Hstar.CastBound
public import Hstar.ChainSelection
import Hstar.ShapeBounds

/-! # Finite shapes with range, chain, order test and selection bounds -/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable

inductive FiniteShape where
  | bool
  | prod (a b : FiniteShape)
  | sum (a b : FiniteShape)
  | maybe (a : FiniteShape)
  | arrow (a b : FiniteShape)

namespace FiniteShape

noncomputable def cast : FiniteShape → Behavior
  | .bool => boolCast
  | .prod a b => prodType a.cast b.cast
  | .sum a b => sumType a.cast b.cast
  | .maybe a => maybeType a.cast
  | .arrow a b => TypeConstruction.arrow a.cast b.cast

def rangeBound : FiniteShape → Nat
  | .bool => 4
  | .prod a b => a.rangeBound * b.rangeBound + 1
  | .sum a b => a.rangeBound + b.rangeBound + 2
  | .maybe a => a.rangeBound + 3
  | .arrow a b => b.rangeBound ^ a.rangeBound

def chains : FiniteShape → Nat
  | .bool => 2
  | .prod a b => a.chains * b.rangeBound + 1
  | .sum a b => a.chains + b.chains + 1
  | .maybe a => a.chains + 1
  | .arrow a b => (.arrow a b : FiniteShape).rangeBound

def tests : FiniteShape → Nat
  | .bool => 2
  | .prod a b => a.tests + b.tests + 1
  | .sum a b => (.sum a b : FiniteShape).rangeBound
  | .maybe a => (.maybe a : FiniteShape).rangeBound
  | .arrow a b => a.rangeBound * b.tests

def width : FiniteShape → Nat
  | .bool => 2
  | .prod a b => max 1 (a.width + b.width)
  | .sum a b => max 2 (max a.width b.width)
  | .maybe a => max 2 a.width
  | .arrow a b => min (a.rangeBound * b.width) (a.chains * b.tests)

theorem bounds (s : FiniteShape) :
    CastBound s.cast s.rangeBound s.width ∧ ChainCover s.chains s.cast ∧ OrderTests s.tests s.cast := by
  induction s with
  | bool => exact ⟨CastBound.bool, ChainCover.bool, OrderTests.bool⟩
  | prod a b ia ib =>
    exact ⟨ia.1.prod ib.1, ia.2.1.prod ia.1.closed ib.1,
      ia.2.2.prod ib.2.2 ia.1.closed ib.1.closed⟩
  | sum a b ia ib =>
    exact ⟨ia.1.sum ib.1, ia.2.1.sum ib.2.1 ia.1.closed ib.1.closed, (ia.1.sum ib.1).tests⟩
  | maybe a ia => exact ⟨ia.1.maybe, ia.2.1.maybe ia.1.closed, ia.1.maybe.tests⟩
  | arrow a b ia ib =>
    have h := ia.1.arrow ib.1
    refine ⟨⟨h.closed, h.range, ?_⟩, h.chains, OrderTests.arrow ia.1 ib.1.closed ib.2.2⟩
    rw [width]
    rcases le_total (a.rangeBound * b.width) (a.chains * b.tests) with e | e
    · rw [min_eq_left e]
      exact h.selection
    · rw [min_eq_right e]
      exact SelectionBound.arrow_chains ia.2.1 ib.2.2 ia.1.closed ib.1.closed

theorem sound (s : FiniteShape) : CastBound s.cast s.rangeBound s.width := s.bounds.1

theorem aConstructor (s : FiniteShape) (g : Behavior) :
    ∃ t : Finset JoinDegree.Instance, t.card ≤ s.width ∧
      app s.cast (app Behavior.aConstructor g) = app s.cast (t.sup (JoinDegree.callback g)) :=
  s.sound.selection.aConstructor s.sound.closed g

end FiniteShape

end Hstar.TypeConstruction
