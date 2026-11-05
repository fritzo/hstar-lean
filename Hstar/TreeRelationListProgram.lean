module

public import Hstar.TreeParserBuilders
public import Hstar.TreeOptionProgram

/-! # Checking indexed lists of certificates with an explicit element checker -/

@[expose] public section

namespace Hstar

namespace TreeCode

def parsedRelationList (element : QuotedTree → QuotedTree → QuotedTree → QuotedTree) :
    QuotedTree → QuotedTree → QuotedTree → QuotedTree
  | .leaf, .leaf, .leaf => .node .leaf .leaf
  | .node s ss, .node t ts, .node h hs =>
    mergeOptionValues (element s t h) (parsedRelationList element ss ts hs)
  | _, _, _ => .leaf

end TreeCode

namespace TreeExpr

def relationListParser (element : TreeExpr 1) : TreeExpr 1 :=
  .branch (.var 0) .leaf
    (.branch (.var 0) .leaf
      (.branch (.var 0)
        (.branch (.var 3) (.branch (.var 1) (.literal (.node .leaf .leaf)) .leaf) .leaf)
        (.branch (.var 5) .leaf
          (.branch (.var 5) .leaf
            (pairOptionValues (.invoke element (triple (.var 3) (.var 1) (.var 5)))
              (.recur (triple (.var 2) (.var 0) (.var 4))))))))

theorem relationListParser_executes (element : TreeExpr 1)
    (f : QuotedTree → QuotedTree → QuotedTree → QuotedTree)
    (he : ∀ s t h, Eval element (fun _ => .node s (.node t h)) element (f s t h))
    (source target input : QuotedTree) :
    Eval (relationListParser element) (fun _ => .node source (.node target input)) (relationListParser element)
      (TreeCode.parsedRelationList f source target input) := by
  induction input generalizing source target with
  | leaf =>
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.branchLeaf (.var _ _)
    cases source with
    | leaf =>
      apply Eval.branchLeaf (.var _ _)
      cases target with
      | leaf => exact .branchLeaf (.var _ _) (.literal _ _)
      | node a b => exact .branchNode (.var _ _) (.leaf _)
    | node a b => cases target <;> exact .branchNode (.var _ _) (.leaf _)
  | node h hs ih1 ih2 =>
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    cases source with
    | leaf => cases target <;> exact .branchLeaf (.var _ _) (.leaf _)
    | node s ss =>
      apply Eval.branchNode (.var _ _)
      cases target with
      | leaf => exact .branchLeaf (.var _ _) (.leaf _)
      | node t ts =>
        apply Eval.branchNode (.var _ _)
        exact .pairOptionValues_raw (.invoke (.triple (.var _ _) (.var _ _) (.var _ _)) (he s t h))
          (.recur (.triple (.var _ _) (.var _ _) (.var _ _)) (ih2 ss ts))

end TreeExpr
end Hstar
