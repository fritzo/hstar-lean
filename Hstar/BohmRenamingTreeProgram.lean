module

public import Hstar.BohmTreeCode
public import Hstar.IndexRenamingCode

/-! # Executable renaming of finite normal trees

The finite map is lifted under lambda and retained under kappa. This one
program supplies shifts and variable-only beta substitution to normalization
and eta comparison. Its theorem is uniform over binding scopes and maps.
-/

@[expose] public section

namespace Hstar.TreeExpr

def bohmRenameCall {n : Nat} (listMode : Bool) (mapping source : TreeExpr n) : TreeExpr n :=
  .recur (.node (.literal (TreeFunction.boolean listMode)) (.node mapping source))

def liftedIndexMap {n : Nat} (mapping : TreeExpr n) : TreeExpr n :=
  .node (.literal (TreeCode.nat 2)) (.node .leaf (.node (.literal (TreeCode.nat 1)) mapping))

def renameBohmBinary : TreeExpr 7 :=
  .branch (.var 0) .leaf (.node (.literal (TreeCode.nat 2)) (.node
    (bohmRenameCall false (.var 5) (.var 1)) (bohmRenameCall false (.var 5) (.var 0))))

def renameBohmHead : TreeExpr 7 :=
  .branch (.var 0) .leaf (.node (.literal (TreeCode.nat 5)) (.node
    (.invoke indexRenamingProgram (.node (.var 5) (.var 1))) (bohmRenameCall true (.var 5) (.var 0))))

def bohmRenamingProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 1)
    (.branch (.var 0) .leaf (.branch (.var 0) .leaf (dispatch (.var 1)
      [(TreeCode.nat 0, .literal (TreeCode.tag 0)), (TreeCode.nat 1, .literal (TreeCode.tag 1)),
       (TreeCode.nat 2, renameBohmBinary),
       (TreeCode.nat 3, .node (.literal (TreeCode.nat 3)) (bohmRenameCall false (liftedIndexMap (.var 3)) (.var 0))),
       (TreeCode.nat 4, .node (.literal (TreeCode.nat 4)) (bohmRenameCall false (.var 3) (.var 0))),
       (TreeCode.nat 5, renameBohmHead)])))
    (.branch (.var 2) .leaf (.branch (.var 0) .leaf (.node
      (bohmRenameCall false (.var 3) (.var 1)) (bohmRenameCall true (.var 3) (.var 0))))))

theorem Eval.bohmRenameCall {program : TreeExpr 1} {m : Nat} {env : Fin m → QuotedTree}
    {mapping source : TreeExpr m} {r : IndexRenaming} {code value : QuotedTree} {listMode : Bool}
    (hm : Eval program env mapping (TreeCode.indexRenaming r)) (ht : Eval program env source code)
    (hr : Eval program (fun _ => .node (TreeFunction.boolean listMode) (.node (TreeCode.indexRenaming r) code)) program value) :
    Eval program env (TreeExpr.bohmRenameCall listMode mapping source) value :=
  .recur (.node (.literal _ _) (.node hm ht)) hr

theorem Eval.liftedIndexMap {program : TreeExpr 1} {m : Nat} {env : Fin m → QuotedTree}
    {mapping : TreeExpr m} {r : IndexRenaming} (h : Eval program env mapping (TreeCode.indexRenaming r)) :
    Eval program env (TreeExpr.liftedIndexMap mapping) (TreeCode.indexRenaming r.lift) :=
  .node (.literal _ _) (.node (.leaf _) (.node (.literal _ _) h))

mutual

theorem bohmRenamingProgram_executes {n m : Nat} (b : Bohm n) (r : IndexRenaming) (ρ : Fin n → Fin m)
    (h : r.Represents ρ) :
    Eval bohmRenamingProgram (fun _ => .node .leaf (.node (TreeCode.indexRenaming r) (TreeCode.bohm b)))
      bohmRenamingProgram (TreeCode.bohm (b.rename ρ)) :=
  match b with
  | .bot => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchLeaf (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (selected := .literal (TreeCode.tag 0)) (by rfl) (.literal _ _)
  | .top => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchLeaf (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (selected := .literal (TreeCode.tag 1)) (by rfl) (.literal _ _)
  | .join a b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchLeaf (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := renameBohmBinary) (by rfl)
    exact .branchNode (.var _ _) (.node (.literal _ _) (.node
      (.bohmRenameCall (.var _ _) (.var _ _) (bohmRenamingProgram_executes a r ρ h))
      (.bohmRenameCall (.var _ _) (.var _ _) (bohmRenamingProgram_executes b r ρ h))))
  | .lam b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchLeaf (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := .node (.literal (TreeCode.nat 3))
      (bohmRenameCall false (liftedIndexMap (.var 3)) (.var 0))) (by rfl)
    exact .node (.literal _ _) (.bohmRenameCall (.liftedIndexMap (.var _ _)) (.var _ _)
      (bohmRenamingProgram_executes b r.lift (LambdaKappa.liftRen ρ) h.lift))
  | .kon b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchLeaf (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := .node (.literal (TreeCode.nat 4))
      (bohmRenameCall false (.var 3) (.var 0))) (by rfl)
    exact .node (.literal _ _) (.bohmRenameCall (.var _ _) (.var _ _) (bohmRenamingProgram_executes b r ρ h))
  | .head v args => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchLeaf (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := renameBohmHead) (by rfl)
    apply Eval.branchNode (.var _ _)
    apply Eval.node (.literal _ _)
    have hi := indexRenamingProgram_executes r v.val
    rw [h v] at hi
    exact .node (.invoke (.node (.var _ _) (.var _ _)) hi)
      (.bohmRenameCall (.var _ _) (.var _ _) (bohmArgsRenamingProgram_executes args r ρ h))

theorem bohmArgsRenamingProgram_executes {n m : Nat} (args : BohmArgs n) (r : IndexRenaming) (ρ : Fin n → Fin m)
    (h : r.Represents ρ) :
    Eval bohmRenamingProgram (fun _ => .node (.node .leaf .leaf) (.node (TreeCode.indexRenaming r) (TreeCode.bohmArgs args)))
      bohmRenamingProgram (TreeCode.bohmArgs (args.rename ρ)) :=
  match args with
  | .nil => .branchNode (.var _ _) (.branchNode (.var _ _) (.branchNode (.var _ _) (.branchLeaf (.var _ _) (.leaf _))))
  | .cons b bs => .branchNode (.var _ _) (.branchNode (.var _ _) (.branchNode (.var _ _) (.branchNode (.var _ _)
      (.node (.bohmRenameCall (.var _ _) (.var _ _) (bohmRenamingProgram_executes b r ρ h))
        (.bohmRenameCall (.var _ _) (.var _ _) (bohmArgsRenamingProgram_executes bs r ρ h))))))

end

end Hstar.TreeExpr
