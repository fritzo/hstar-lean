import Hstar.A.Saturation
import Hstar.A.Prune
import Hstar.A.StackLowering
import Hstar.A.StagePairs
import Hstar.Pomagma.ALowering

/-! Executable checks for A lowering before abstraction. -/

open Hstar Hstar.AStopping

private def r : Body := .var 1
private def s : Body := .var 0
private def cancel : Body := .app r (.app s (.const .k))
private def probe : Body := .app r (.app (.app s s) r)
private def wide : Body := .app r (.app (.app (.app s cancel) probe) r)
private def mixed : Body := .app (.app cancel probe) wide

#guard lowerBody cancel = Term.k
#guard lowerBody probe = Term.top
#guard lowerBody mixed = Term.app (.app .k .top) .top
#guard ((recognize mixed).map Calls.width) == some 2
#guard lowerBody (.app r s) = Term.app .aConstructor (Expr.app r s).bindAll
#guard lowerBody (.app s (.app r (.const .k))) =
  Term.app .aConstructor (Expr.app s (.app r (.const .k))).bindAll
#guard (delayTable 57 (by decide)).cutoff (delayEvidence 57 (by decide)) == 58

section
open Hstar.ScopedOrder.Prune

private def joinBody (a b : Body) : Body := .app (.app (.const .j) a) b
private def inspect : Solver := search noHints 8
private def x : Body := .const .k
private def y : Body := .const .s
private def wrapped : Body := .app s (joinBody (.app r x) y)
private def covered : Body := joinBody x wrapped
private def blocked : Body := .app r (joinBody (.app s x) y)
private def split : Body := joinBody x (.app r y)

-- The unit comparison requires the shared pair. It survives under a
-- function that may duplicate its argument, and leaves a residual binder.
#guard (search noHints 1 x wrapped).isSome = false
#guard (inspect x wrapped).isSome
#guard (sweep inspect (.app (.const .w) covered)).val = .app (.const .w) wrapped
#guard (sweep noHints covered).val = covered
#guard (sweep inspect (joinBody wrapped x)).val = wrapped
#guard (inspect blocked split).isSome
#guard (sweep inspect (joinBody blocked split)).val = split

-- A comparison after binding alone cannot justify this substitution.
#guard (inspect (.const .div) r).isSome = false
#guard (sweep inspect (joinBody r (.const .div))).val = joinBody r (.const .div)

-- Cancellation works even when the payload still needs the same pair.
#guard (sweep noHints (.app r (.app s wrapped))).val = wrapped
#guard lower inspect (joinBody probe probe) = Term.top
open Hstar.ScopedOrder.Saturation

private def w : Body := .const .w
private def clauses : List Clause :=
  [Clause.app w w x wrapped, Clause.toSection x (joinBody (.app r x) y),
   Clause.joinLeft (.app r x) y, Clause.refl w]

-- Three rounds, starting from no comparison assumptions. A direct table
-- lookup alone suffices for deletion in the final sweep.
#guard (run clauses 2 ∅).card = 3
#guard (saturate clauses ∅).card = 4
#guard (proved clauses (.app w x) (.app w wrapped)).isSome
#guard (proved clauses (.app w wrapped) (.app w x)).isSome = false
#guard (sweep (proved clauses) (joinBody (.app w x) (.app w wrapped))).val = .app w wrapped

-- Without the join rule the goal is conditional on its missing conclusion.
#guard (saturate (clauses.take 2 ++ [Clause.refl w]) ∅).card = 1
#guard (saturate (clauses.take 2 ++ [Clause.refl w])
  {(.app r x, joinBody (.app r x) y)}).card = 4

end
