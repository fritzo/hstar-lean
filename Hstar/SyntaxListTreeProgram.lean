module

public import Hstar.TreeListProgram
public import Hstar.ProgramTreeProgram
public import Hstar.TreeParserBuilders

/-! # Compiled lists of projections and scoped programs -/

@[expose] public section

namespace Hstar.TreeExpr

def programListParser : TreeExpr 1 := listParser programParser

theorem programListParser_executes (n : Nat) (input : QuotedTree) :
    Eval programListParser (fun _ => .node (TreeCode.nat n) input) programListParser
      (TreeCode.optional (TreeCode.list TreeCode.program) (TreeCode.getList (TreeCode.getProgram n) input)) := by
  apply listParser_executes programParser (TreeCode.nat n) (TreeCode.getProgram n) TreeCode.program
  intro input
  rw [← TreeCode.parsedProgram_correct]
  exact programParser_executes n input

def projectionElementParser : TreeExpr 1 := .invoke projectionProgram (right (.var 0))

theorem projectionElementParser_executes (parameter input : QuotedTree) :
    Eval projectionElementParser (fun _ => .node parameter input) projectionElementParser
      (TreeCode.optional TreeCode.projection (TreeCode.getProjection input)) := by
  rw [← TreeCode.parsedProjection_correct]
  exact .invoke (.second (.var _ _)) (projectionProgram_executes input)

def projectionListParser : TreeExpr 1 := listParser projectionElementParser

theorem projectionListParser_executes (parameter input : QuotedTree) :
    Eval projectionListParser (fun _ => .node parameter input) projectionListParser
      (TreeCode.optional (TreeCode.list TreeCode.projection) (TreeCode.getList TreeCode.getProjection input)) :=
  listParser_executes projectionElementParser parameter TreeCode.getProjection TreeCode.projection
    (projectionElementParser_executes parameter) input

end Hstar.TreeExpr
