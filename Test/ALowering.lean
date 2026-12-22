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
