import Hstar.Pomagma.IntersectionPass

/-! Executable regression checks for the raw SKJ pass. -/

open Hstar Hstar.Pomagma.Completed.Lowering

private def a := Plan.arr divPlan divPlan
private def b := Plan.arr a a
private def c := Plan.arr b a

private def matchesLowering (p : Plan) : Bool :=
  let out := lower 512 [divPlan] p.source
  decide (out = p.lower ∧ out ≠ p.source)

#guard (a.outputs, a.tests) == (4, 2)
#guard (b.outputs, b.tests) == (256, 8)
#guard c.tests == 512
#guard matchesLowering (.meet a .k)
#guard matchesLowering (.curry c)
#guard matchesLowering (.both b divPlan)
#guard matchesLowering (.both divPlan b)
#guard (kernel 512).appCount == 189
#guard (Plan.curry c).source.appCount == 5601
#guard (Plan.curry c).lower.appCount == 5540

-- Refuse a mismatched proposal, leave an unregistered base alone and descend
-- through a consumer. The last case skips a tower of unused output bounds.
#guard (checked .k (some a)).isNone
#guard lower 512 [] (.app .intersection .div) = Term.app .intersection .div
#guard lower 1 [divPlan] (Plan.curry a).source = (Plan.curry a).source
#guard lower 2 [divPlan] (.app .k (Plan.curry a).source) = Term.app .k (Plan.curry a).lower
#guard !(Plan.curry (.curry (.curry c))).fits 512 false false
