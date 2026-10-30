module

public import Hstar.TreeNormalizationCode
public import Hstar.ExecutableDecorationCode

/-! # Executable codes returned by normalization-certificate validation

The input proof format may omit constructor operands that the indexed
source determines. Execution needs the variable index and arrow codomain;
the validator reconstructs and retains these in its canonical output.
-/

@[expose] public section

namespace Hstar.TreeCode

mutual

def executableNormalization {n : Nat} {t : CutProgram n} {args : List (CutProgram n)} :
    CutNormalization t args → QuotedTree
  | .bot _ => tag 0
  | .top _ => tag 1
  | .var v hs => tag 2 (.node (nat v.val) (executableNormalizations hs))
  | .app h => tag 3 (executableNormalization h)
  | .lam h => tag 4 (executableNormalization h)
  | .beta h => tag 5 (executableNormalization h)
  | .kon h => tag 6 (executableNormalization h)
  | .drop h => tag 7 (executableNormalization h)
  | .join h k => tag 8 (.node (executableNormalization h) (executableNormalization k))
  | .project (t := source) (args := pending) h d ds =>
    tag 9 (.node (program source) (.node (list program pending)
      (.node (executableNormalization h) (.node (executableDecoration d) (executableDecorations ds)))))
  | .arrowApply a b h => tag 10 (.node (list projection a) (.node (projection b) (executableNormalization h)))
  | .ignorePartial zs _ h _ => tag 11 (.node (list program zs) (executableNormalization h))
  | .ignoreFull (args := rest) zs front _ _ h =>
    tag 12 (.node (list program zs) (.node (list program front) (.node (list program rest) (executableNormalization h))))

def executableNormalizations {n : Nat} {args : List (CutProgram n)} : CutNormalizations args → QuotedTree
  | .nil => .leaf
  | .cons h hs => .node (executableNormalization h) (executableNormalizations hs)

end

end Hstar.TreeCode
