module

public import Hstar.NormalizationTreeProgram

/-! # Composing checked projection decorations and their lists -/

@[expose] public section

namespace Hstar.TreeExpr

def decorationComposeBinary (k : Nat) : TreeExpr 5 :=
  .branch (.var 0) .leaf (syntaxTag k (.node
    (.recur (.node (left (right (.var 5))) (.var 1)))
    (.recur (.node (right (right (.var 5))) (.var 0)))))

def decorationCompositionProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 0) .leaf (dispatch (.var 1)
    [(TreeCode.nat 0, .var 3), (TreeCode.nat 1, .var 3), (TreeCode.nat 2, .var 3),
     (TreeCode.nat 3, decorationComposeBinary 3), (TreeCode.nat 4, decorationComposeBinary 4),
     (TreeCode.nat 5, syntaxTag 5 (.recur (.node (right (.var 3)) (.var 0)))),
     (TreeCode.nat 6, syntaxTag 6 (.recur (.node (right (.var 3)) (.var 0)))),
     (TreeCode.nat 7, .node (left (.var 3)) (.node (left (.var 0))
       (.recur (.node (right (right (.var 3))) (right (.var 0)))))),
     (TreeCode.nat 8, syntaxTag 8 (.node (left (.var 0))
       (.recur (.node (.var 3) (right (.var 0))))))]))

theorem decorationCompositionProgram_executes {n : Nat} {u v : CutProgram n} (e : CutDecoration u v) :
    {t : CutProgram n} → (d : CutDecoration t u) →
    Eval decorationCompositionProgram (fun _ => .node (TreeCode.executableDecoration d) (TreeCode.executableDecoration e))
      decorationCompositionProgram (TreeCode.executableDecoration (d.trans e)) :=
  match e with
  | .var v => fun d => by
    cases d with
    | var =>
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      exact Eval.dispatch_lookup (.var _ _) (by rfl) (.var _ 3)
  | .bot => fun d => by
    cases d with
    | bot =>
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      exact Eval.dispatch_lookup (.var _ _) (by rfl) (.var _ 3)
  | .top => fun d => by
    cases d with
    | top =>
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      exact Eval.dispatch_lookup (.var _ _) (by rfl) (.var _ 3)
  | .app ef ex => fun d => by
    cases d with
    | app df dx =>
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      apply Eval.dispatch_lookup (.var _ _) (by rfl)
      exact .branchNode (.var _ _) (.syntaxTag (.node
        (.recur (.node (.first (.second (.var _ 5))) (.var _ 1)) (decorationCompositionProgram_executes ef df))
        (.recur (.node (.second (.second (.var _ 5))) (.var _ 0)) (decorationCompositionProgram_executes ex dx))))
  | .join ef ex => fun d => by
    cases d with
    | join df dx =>
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      apply Eval.dispatch_lookup (.var _ _) (by rfl)
      exact .branchNode (.var _ _) (.syntaxTag (.node
        (.recur (.node (.first (.second (.var _ 5))) (.var _ 1)) (decorationCompositionProgram_executes ef df))
        (.recur (.node (.second (.second (.var _ 5))) (.var _ 0)) (decorationCompositionProgram_executes ex dx))))
  | .lam eb => fun d => by
    cases d with
    | lam db =>
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      apply Eval.dispatch_lookup (.var _ _) (by rfl)
      exact .syntaxTag (.recur (.node (.second (.var _ 3)) (.var _ 0)) (decorationCompositionProgram_executes eb db))
  | .kon eb => fun d => by
    cases d with
    | kon db =>
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      apply Eval.dispatch_lookup (.var _ _) (by rfl)
      exact .syntaxTag (.recur (.node (.second (.var _ 3)) (.var _ 0)) (decorationCompositionProgram_executes eb db))
  | .cut p eb => fun d => by
    cases d with
    | cut _ db =>
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      apply Eval.dispatch_lookup (.var _ _) (by rfl)
      exact .node (.first (.var _ 3)) (.node (.first (.var _ 0))
        (.recur (.node (.second (.second (.var _ 3))) (.second (.var _ 0))) (decorationCompositionProgram_executes eb db)))
    | mask _ db =>
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      apply Eval.dispatch_lookup (.var _ _) (by rfl)
      exact .node (.first (.var _ 3)) (.node (.first (.var _ 0))
        (.recur (.node (.second (.second (.var _ 3))) (.second (.var _ 0))) (decorationCompositionProgram_executes eb db)))
  | .mask p eb => fun d => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact .syntaxTag (.node (.first (.var _ 0))
      (.recur (.node (.var _ 3) (.second (.var _ 0))) (decorationCompositionProgram_executes eb d)))

def decorationsCompositionProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 0) .leaf (.branch (.var 3) .leaf
    (.node (.invoke decorationCompositionProgram (.node (.var 1) (.var 3))) (.recur (.node (.var 0) (.var 2))))))

theorem decorationsCompositionProgram_executes {n : Nat} {ys zs : List (CutProgram n)} (e : CutDecorations ys zs) :
    {xs : List (CutProgram n)} → (d : CutDecorations xs ys) →
    Eval decorationsCompositionProgram (fun _ => .node (TreeCode.executableDecorations d) (TreeCode.executableDecorations e))
      decorationsCompositionProgram (TreeCode.executableDecorations (d.trans e)) :=
  match e with
  | .nil => fun d => by cases d; exact .branchNode (.var _ _) (.branchLeaf (.var _ _) (.leaf _))
  | .cons eh et => fun d => by
    cases d with
    | cons dh dt =>
      exact .branchNode (.var _ _) (.branchNode (.var _ _) (.branchNode (.var _ _)
        (.node (.invoke (.node (.var _ 1) (.var _ 3)) (decorationCompositionProgram_executes eh dh))
          (.recur (.node (.var _ 0) (.var _ 2)) (decorationsCompositionProgram_executes et dt)))))

end Hstar.TreeExpr
