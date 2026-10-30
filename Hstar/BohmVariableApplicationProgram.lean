module

public import Hstar.BohmRenamingTreeProgram
public import Hstar.CertificateTreeOperations

/-! # Normal application to a variable, without general beta normalization -/

@[expose] public section

namespace Hstar.TreeExpr

def bohmAppVarJoin : TreeExpr 5 :=
  .branch (.var 0) .leaf (.node (.literal (TreeCode.nat 2)) (.node
    (.recur (.node (.var 5) (.var 1))) (.recur (.node (.var 5) (.var 0)))))

def bohmAppVarLam : TreeExpr 5 :=
  .invoke bohmRenamingProgram (.node .leaf (.node
    (.node (.literal (TreeCode.nat 2)) (.node (.var 3) (.literal (TreeCode.indexRenaming .identity)))) (.var 0)))

def bohmAppVarHead : TreeExpr 5 :=
  .branch (.var 0) .leaf (.node (.literal (TreeCode.nat 5)) (.node (.var 1)
    (.invoke listAppendProgram (.node (.var 0)
      (.node (.node (.literal (TreeCode.nat 5)) (.node (.var 5) .leaf)) .leaf)))))

def bohmAppVarProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 0) .leaf (dispatch (.var 1)
    [(TreeCode.nat 0, .literal (TreeCode.tag 0)), (TreeCode.nat 1, .literal (TreeCode.tag 1)),
     (TreeCode.nat 2, bohmAppVarJoin), (TreeCode.nat 3, bohmAppVarLam),
     (TreeCode.nat 4, .var 0), (TreeCode.nat 5, bohmAppVarHead)]))

theorem bohmAppVarProgram_executes {n : Nat} (b : Bohm n) (v : Fin n) :
    Eval bohmAppVarProgram (fun _ => .node (TreeCode.nat v.val) (TreeCode.bohm b)) bohmAppVarProgram
      (TreeCode.bohm (b.appVar v)) :=
  match b with
  | .bot => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (selected := .literal (TreeCode.tag 0)) (by rfl) (.literal _ _)
  | .top => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (selected := .literal (TreeCode.tag 1)) (by rfl) (.literal _ _)
  | .join a b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := bohmAppVarJoin) (by rfl)
    exact .branchNode (.var _ _) (.node (.literal _ _) (.node
      (.recur (.node (.var _ _) (.var _ _)) (bohmAppVarProgram_executes a v))
      (.recur (.node (.var _ _) (.var _ _)) (bohmAppVarProgram_executes b v))))
  | .lam b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := bohmAppVarLam) (by rfl)
    have hr := bohmRenamingProgram_executes b (.cons v.val .identity) (Fin.cases v id)
      (fun i => Fin.cases rfl (fun _ => rfl) i)
    exact .invoke (.node (.leaf _) (.node (.node (.literal _ _) (.node (.var _ _) (.literal _ _))) (.var _ _))) hr
  | .kon b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (selected := .var 0) (by rfl) (.var _ _)
  | .head w args => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := bohmAppVarHead) (by rfl)
    apply Eval.branchNode (.var _ _)
    apply Eval.node (.literal _ _)
    rw [TreeCode.bohmArgs_snoc]
    apply Eval.node (.var _ _)
    have hl := listAppendProgram_executes TreeCode.bohm args.elems [Bohm.head v .nil]
    rw [← TreeCode.bohmArgs_eq_list] at hl
    exact .invoke (.node (.var _ _) (.node (.node (.literal _ _) (.node (.var _ _) (.leaf _))) (.leaf _))) hl

end Hstar.TreeExpr
