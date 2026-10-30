module

public import Hstar.ExecutableDecorationCode
public import Hstar.ProjectionCompositionTreeProgram

/-! # Executable root decomposition of a checked decoration

Inserted masks are composed at the root. The first native constructor and
all its children are returned unchanged, retaining sharing of their code.
-/

@[expose] public section

namespace Hstar

def NativeCutDecoration.toDecoration {n : Nat} {t u : CutProgram n} :
    NativeCutDecoration t u → CutDecoration t u
  | .var v => .var v
  | .bot => .bot
  | .top => .top
  | .app f x => .app f x
  | .join f x => .join f x
  | .lam b => .lam b
  | .kon b => .kon b
  | .cut p b => .cut p b

namespace TreeCode

def executableNativeDecoration {n : Nat} {t u : CutProgram n} (d : NativeCutDecoration t u) : QuotedTree :=
  executableDecoration d.toDecoration

def executableDecorationRoot {n : Nat} {t u : CutProgram n} (d : CutDecoration t u) : QuotedTree :=
  .node (projection d.root.projection) (executableNativeDecoration d.root.native)

end TreeCode

namespace TreeExpr

def decorationRootMask : TreeExpr 3 :=
  .branch (.var 0) .leaf (.branch (.recur (.var 0)) .leaf
    (.node (.invoke projectionComposeProgram (.node (.var 3) (.var 1))) (.var 0)))

def decorationRootProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (dispatch (.var 1) [(TreeCode.nat 8, decorationRootMask)]
    (.node (.literal (TreeCode.projection .identity)) (.var 2)))

theorem decorationRootProgram_native {n : Nat} {t u : CutProgram n} (d : NativeCutDecoration t u) :
    Eval decorationRootProgram (fun _ => TreeCode.executableNativeDecoration d) decorationRootProgram
      (.node (TreeCode.projection .identity) (TreeCode.executableNativeDecoration d)) := by
  cases d <;>
    (apply Eval.branchNode (.var _ _)
     exact Eval.dispatch_none (.var _ _) (by rfl) (.node (.literal _ _) (.var _ 2)))

theorem decorationRootProgram_executes {n : Nat} {t u : CutProgram n} (d : CutDecoration t u) :
    Eval decorationRootProgram (fun _ => TreeCode.executableDecoration d) decorationRootProgram
      (TreeCode.executableDecorationRoot d) :=
  match d with
  | .var v => decorationRootProgram_native (.var v)
  | .bot => decorationRootProgram_native .bot
  | .top => decorationRootProgram_native .top
  | .app f x => decorationRootProgram_native (.app f x)
  | .join f x => decorationRootProgram_native (.join f x)
  | .lam b => decorationRootProgram_native (.lam b)
  | .kon b => decorationRootProgram_native (.kon b)
  | .cut p b => decorationRootProgram_native (.cut p b)
  | .mask p b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.recur (.var _ 0) (decorationRootProgram_executes b))
    exact .node (.invoke (.node (.var _ 3) (.var _ 1))
      (projectionComposeProgram_executes p b.root.projection)) (.var _ 0)

end TreeExpr
end Hstar
