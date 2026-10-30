module

public import Hstar.ExecutableDecorationCode
public import Hstar.IndexRenamingCode
public import Hstar.NormalizationTreeProgram

/-! # Renaming checked decoration data with finite index maps -/

@[expose] public section

namespace Hstar.TreeExpr

def decorationRenameBinary (k : Nat) : TreeExpr 5 :=
  .branch (.var 0) .leaf (syntaxTag k (.node
    (.recur (.node (.var 5) (.var 1))) (.recur (.node (.var 5) (.var 0)))))

def decorationRenameProjection (k : Nat) : TreeExpr 5 :=
  .branch (.var 0) .leaf (syntaxTag k (.node (.var 1) (.recur (.node (.var 5) (.var 0)))))

def decorationRenamingProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 0) .leaf (dispatch (.var 1)
    [(TreeCode.nat 0, syntaxTag 0 (.invoke indexRenamingProgram (.node (.var 3) (.var 0)))),
     (TreeCode.nat 1, .var 2), (TreeCode.nat 2, .var 2),
     (TreeCode.nat 3, decorationRenameBinary 3), (TreeCode.nat 4, decorationRenameBinary 4),
     (TreeCode.nat 5, syntaxTag 5 (.recur (.node (liftedIndexMap (.var 3)) (.var 0)))),
     (TreeCode.nat 6, syntaxTag 6 (.recur (.node (.var 3) (.var 0)))),
     (TreeCode.nat 7, decorationRenameProjection 7), (TreeCode.nat 8, decorationRenameProjection 8)]))

theorem decorationRenamingProgram_executes {n m : Nat} {t u : CutProgram n} (d : CutDecoration t u)
    (r : IndexRenaming) (ρ : Fin n → Fin m) (h : r.Represents ρ) :
    Eval decorationRenamingProgram (fun _ => .node (TreeCode.indexRenaming r) (TreeCode.executableDecoration d))
      decorationRenamingProgram (TreeCode.executableDecoration (d.rename ρ)) :=
  match d with
  | .var v => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    have hi := indexRenamingProgram_executes r v.val
    rw [h v] at hi
    exact .syntaxTag (.invoke (.node (.var _ 3) (.var _ 0)) hi)
  | .bot => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (by rfl) (.var _ 2)
  | .top => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (by rfl) (.var _ 2)
  | .app f x => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact .branchNode (.var _ _) (.syntaxTag (.node
      (.recur (.node (.var _ 5) (.var _ 1)) (decorationRenamingProgram_executes f r ρ h))
      (.recur (.node (.var _ 5) (.var _ 0)) (decorationRenamingProgram_executes x r ρ h))))
  | .join f x => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact .branchNode (.var _ _) (.syntaxTag (.node
      (.recur (.node (.var _ 5) (.var _ 1)) (decorationRenamingProgram_executes f r ρ h))
      (.recur (.node (.var _ 5) (.var _ 0)) (decorationRenamingProgram_executes x r ρ h))))
  | .lam b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact .syntaxTag (.recur (.node (.liftedIndexMap (.var _ 3)) (.var _ 0))
      (decorationRenamingProgram_executes b r.lift (LambdaKappa.liftRen ρ) h.lift))
  | .kon b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact .syntaxTag (.recur (.node (.var _ 3) (.var _ 0)) (decorationRenamingProgram_executes b r ρ h))
  | .cut p b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact .branchNode (.var _ _) (.syntaxTag (.node (.var _ 1)
      (.recur (.node (.var _ 5) (.var _ 0)) (decorationRenamingProgram_executes b r ρ h))))
  | .mask p b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact .branchNode (.var _ _) (.syntaxTag (.node (.var _ 1)
      (.recur (.node (.var _ 5) (.var _ 0)) (decorationRenamingProgram_executes b r ρ h))))

end Hstar.TreeExpr
