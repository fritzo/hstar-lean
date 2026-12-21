module

public import Hstar.SeparatedFamily
import Hstar.SelectionData
import Mathlib.Data.Fintype.EquivFin

/-!
# Exact selection on finite joins

The rules at a fixed index type give the same constructor costs when
only finite joins must be preserved. In particular, they apply to
closures with an unattained limit.
-/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior TestingLogic.Testable

variable {k l : Nat} {a b : Behavior}

namespace FiniteSelection

theorem prod (h : FiniteSelection k a) (g : FiniteSelection l b)
    (ha : IsClosure a) (hb : IsClosure b) :
    FiniteSelection (max 1 (k + l)) (prodType a b) :=
  of_indexed (closure_intersection _ _) fun ι _ =>
    SelectionAt.prod (h.indexed ha ι) (g.indexed hb ι) ha hb

theorem sum (h : FiniteSelection k a) (g : FiniteSelection l b)
    (ha : IsClosure a) (hb : IsClosure b) :
    FiniteSelection (max 2 (max k l)) (sumType a b) :=
  of_indexed (closure_intersection _ _) fun ι _ =>
    SelectionAt.sum (h.indexed ha ι) (g.indexed hb ι) ha hb

theorem maybe (h : FiniteSelection k a) (ha : IsClosure a) :
    FiniteSelection (max 2 k) (maybeType a) :=
  of_indexed (closure_intersection _ _) fun ι _ => SelectionAt.maybe (h.indexed ha ι) ha

theorem arrow (h : FiniteSelection k b) (ha : IsClosure a) (hb : IsClosure b)
    (xs : Finset Behavior) (hx : ∀ x, app a x ∈ xs) :
    FiniteSelection (xs.card * k) (TypeConstruction.arrow a b) :=
  of_indexed (ha.arrow hb) fun ι _ => SelectionAt.arrow (h.indexed hb ι) ha hb xs hx

end FiniteSelection

theorem SeparatedFamily.finite_lower (h : SeparatedFamily k a) (ha : IsClosure a)
    (hs : FiniteSelection l a) : k ≤ l :=
  h.lowerAt (hs.indexed ha _)

end Hstar.TypeConstruction
