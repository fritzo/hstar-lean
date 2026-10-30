module

public import Hstar.DecorationTreeProgram
public import Hstar.TreeRelationListProgram

/-! # Checking source- and target-indexed lists of refinements -/

@[expose] public section

namespace Hstar

namespace TreeCode

private theorem mergeOptionValues_decorations {n : Nat} {s t : CutProgram n}
    {ss ts : List (CutProgram n)} (a : Option (CutDecoration s t)) (b : Option (CutDecorations ss ts)) :
    mergeOptionValues (optional executableDecoration a) (optional executableDecorations b) =
      optional executableDecorations (do return CutDecorations.cons (← a) (← b)) := by
  cases a <;> cases b <;> rfl

theorem parsedRelationList_decorations {n : Nat} (ss ts : List (CutProgram n)) (input : QuotedTree) :
    parsedRelationList parsedDecoration (list program ss) (list program ts) input =
      optional executableDecorations (getDecorations ss ts input) := by
  induction ss generalizing ts input with
  | nil => cases ts <;> cases input <;> rfl
  | cons s ss ih =>
    cases ts with
    | nil => cases input <;> rfl
    | cons t ts =>
      cases input with
      | leaf => rfl
      | node h hs =>
        change mergeOptionValues (parsedDecoration (program s) (program t) h)
          (parsedRelationList parsedDecoration (list program ss) (list program ts) hs) = _
        rw [parsedDecoration_correct, ih, mergeOptionValues_decorations]
        rfl

end TreeCode

namespace TreeExpr

def decorationListParser : TreeExpr 1 := relationListParser decorationParser

theorem decorationListParser_executes {n : Nat} (ss ts : List (CutProgram n)) (input : QuotedTree) :
    Eval decorationListParser (fun _ => .node (TreeCode.list TreeCode.program ss)
      (.node (TreeCode.list TreeCode.program ts) input)) decorationListParser
      (TreeCode.optional TreeCode.executableDecorations (TreeCode.getDecorations ss ts input)) := by
  rw [← TreeCode.parsedRelationList_decorations]
  exact relationListParser_executes decorationParser TreeCode.parsedDecoration decorationParser_executes _ _ input

end TreeExpr
end Hstar
