module

public import Hstar.TreeOptionProgram

/-!
# Compiled list parsing with a parameterized element parser

The list parser retains a shared parameter for the element parser, used
for example as the scope bound for a list of programs. The execution
contract only assumes the element parser on that parameter.
-/

@[expose] public section

namespace Hstar.TreeExpr

def listParser (element : TreeExpr 1) : TreeExpr 1 :=
  .branch (.var 0) .leaf
    (.branch (.var 0) (.literal (.node .leaf .leaf))
      (pairOptionValues (.invoke element (.node (.var 3) (.var 1)))
        (.recur (.node (.var 3) (.var 0)))))

theorem listParser_executes {α : Type} (element : TreeExpr 1) (parameter : QuotedTree)
    (decode : QuotedTree → Option α) (encode : α → QuotedTree)
    (he : ∀ input, Eval element (fun _ => .node parameter input) element (TreeCode.optional encode (decode input)))
    (input : QuotedTree) :
    Eval (listParser element) (fun _ => .node parameter input) (listParser element)
      (TreeCode.optional (TreeCode.list encode) (TreeCode.getList decode input)) := by
  induction input with
  | leaf => exact .branchNode (.var _ _) (.branchLeaf (.var _ _) (.literal _ _))
  | node a b ha hb =>
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    exact .consOption encode (.invoke (.node (.var _ _) (.var _ _)) (he a))
      (.recur (.node (.var _ _) (.var _ _)) hb)

end Hstar.TreeExpr
