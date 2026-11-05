module

public import Hstar.CertificateTreeOperations
public import Hstar.ExecutableDecorationCode

/-! # Reusing program-list operations on executable decoration codes -/

@[expose] public section

namespace Hstar.TreeCode

def dropList : Nat → QuotedTree → QuotedTree
  | 0, xs => xs
  | _ + 1, .leaf => .leaf
  | n + 1, .node _ xs => dropList n xs

def decorationEntries {n : Nat} {ts us : List (CutProgram n)} : CutDecorations ts us → List QuotedTree
  | .nil => []
  | .cons d ds => executableDecoration d :: decorationEntries ds

theorem executableDecorations_eq_entries {n : Nat} {ts us : List (CutProgram n)} (ds : CutDecorations ts us) :
    executableDecorations ds = list id (decorationEntries ds) :=
  match ds with
  | .nil => rfl
  | .cons d ds => congrArg (QuotedTree.node (executableDecoration d)) (executableDecorations_eq_entries ds)

theorem decorationEntries_length {n : Nat} {ts us : List (CutProgram n)} (ds : CutDecorations ts us) :
    (decorationEntries ds).length = us.length :=
  match ds with
  | .nil => rfl
  | .cons d ds => congrArg Nat.succ (decorationEntries_length ds)

theorem executableDecorations_splitRight {n : Nat} (front rest : List (CutProgram n))
    {target : List (CutProgram n)} (ds : CutDecorations (front ++ rest) target) :
    dropList front.length (executableDecorations ds) = executableDecorations (ds.split front rest).right := by
  induction front generalizing target with
  | nil => rfl
  | cons t ts ih =>
    cases ds with
    | cons d ds => exact ih ds

end TreeCode

namespace TreeExpr

theorem decorationAppsProgram_executes {n : Nat} {args rest : List (CutProgram n)} (ds : CutDecorations args rest) :
    {t u : CutProgram n} → (d : CutDecoration t u) →
    Eval programAppsProgram (fun _ => .node (TreeCode.executableDecoration d) (TreeCode.executableDecorations ds))
      programAppsProgram (TreeCode.executableDecoration (d.apps ds)) :=
  match ds with
  | .nil => fun _d => .branchNode (.var _ _) (.branchLeaf (.var _ _) (.var _ _))
  | .cons dx ds => fun d => .branchNode (.var _ _) (.branchNode (.var _ _)
      (.recur (.node (.node (.literal _ _) (.node (.var _ 3) (.var _ 1))) (.var _ 0))
        (decorationAppsProgram_executes ds (.app d dx))))

theorem decorationChainProgram_executes {n : Nat} {t u : CutProgram n} (ps : List EtaProjection) (d : CutDecoration t u) :
    Eval programChainProgram (fun _ => .node (TreeCode.list TreeCode.projection ps) (TreeCode.executableDecoration d))
      programChainProgram (TreeCode.executableDecoration (CutDecoration.chain ps d)) := by
  induction ps with
  | nil => exact .branchNode (.var _ _) (.branchLeaf (.var _ _) (.var _ _))
  | cons p ps ih => exact .branchNode (.var _ _) (.branchNode (.var _ _)
      (.node (.literal _ _) (.node (.var _ 1) (.recur (.node (.var _ 0) (.var _ 2)) ih))))

def listDropProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 1) (.var 0)
    (.branch (.var 2) .leaf (.recur (.node (.var 2) (.var 0)))))

theorem listDropProgram_executes (count : Nat) (xs : QuotedTree) :
    Eval listDropProgram (fun _ => .node (TreeCode.nat count) xs) listDropProgram (TreeCode.dropList count xs) := by
  induction count generalizing xs with
  | zero => exact .branchNode (.var _ _) (.branchLeaf (.var _ _) (.var _ 0))
  | succ count ih =>
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    cases xs with
    | leaf => exact .branchLeaf (.var _ _) (.leaf _)
    | node x xs => exact .branchNode (.var _ _) (.recur (.node (.var _ 2) (.var _ 0)) (ih xs))

theorem decorationsDropProgram_executes {n : Nat} (front rest : List (CutProgram n))
    {target : List (CutProgram n)} (ds : CutDecorations (front ++ rest) target) :
    Eval listDropProgram (fun _ => .node (TreeCode.nat front.length) (TreeCode.executableDecorations ds)) listDropProgram
      (TreeCode.executableDecorations (ds.split front rest).right) := by
  rw [← TreeCode.executableDecorations_splitRight]
  exact listDropProgram_executes _ _

theorem decorationsLengthProgram_executes {n : Nat} {ts us : List (CutProgram n)} (ds : CutDecorations ts us) :
    Eval listLengthProgram (fun _ => TreeCode.executableDecorations ds) listLengthProgram (TreeCode.nat us.length) := by
  rw [TreeCode.executableDecorations_eq_entries, ← TreeCode.decorationEntries_length ds]
  exact listLengthProgram_executes id (TreeCode.decorationEntries ds)

end TreeExpr
end Hstar
