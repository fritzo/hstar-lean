module

public import Hstar.CutDecoration
public import Hstar.TreeCode

/-! # Decoration codes retaining the operands needed for execution

Source/target validation reconstructs variable indices and projection
operands. Keeping them in the checked output makes later composition,
substitution, and root decomposition operations independent of the original
indexed program trees. The external certificate format is unchanged.
-/

@[expose] public section

namespace Hstar.TreeCode

def executableDecoration {n : Nat} {t u : CutProgram n} : CutDecoration t u → QuotedTree
  | .var v => tag 0 (nat v.val)
  | .bot => tag 1
  | .top => tag 2
  | .app f x => tag 3 (.node (executableDecoration f) (executableDecoration x))
  | .join f x => tag 4 (.node (executableDecoration f) (executableDecoration x))
  | .lam b => tag 5 (executableDecoration b)
  | .kon b => tag 6 (executableDecoration b)
  | .cut p b => tag 7 (.node (projection p) (executableDecoration b))
  | .mask p b => tag 8 (.node (projection p) (executableDecoration b))

def executableDecorations {n : Nat} {ts us : List (CutProgram n)} : CutDecorations ts us → QuotedTree
  | .nil => .leaf
  | .cons d ds => .node (executableDecoration d) (executableDecorations ds)

theorem executableDecoration_refl {n : Nat} (t : CutProgram n) :
    executableDecoration (CutDecoration.refl t) = program t :=
  match t with
  | .var _ => rfl
  | .bot => rfl
  | .top => rfl
  | .app f x => by simp only [CutDecoration.refl, executableDecoration, program, executableDecoration_refl]
  | .join f x => by simp only [CutDecoration.refl, executableDecoration, program, executableDecoration_refl]
  | .lam b => congrArg (fun d => tag 5 d) (executableDecoration_refl b)
  | .kon b => congrArg (fun d => tag 6 d) (executableDecoration_refl b)
  | .cut p b => congrArg (fun d => tag 7 (.node (projection p) d)) (executableDecoration_refl b)

theorem executableDecorations_refl {n : Nat} (args : List (CutProgram n)) :
    executableDecorations (CutDecorations.refl args) = list program args :=
  match args with
  | [] => rfl
  | t :: args => congrArg₂ QuotedTree.node (executableDecoration_refl t) (executableDecorations_refl args)

end Hstar.TreeCode
