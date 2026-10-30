module

public import Hstar.BohmTreeCode
public import Hstar.CertificateTreeOperations

/-! # Computing normal-form weights with Scott numerals -/

@[expose] public section

namespace Hstar.TreeExpr

def natAddProgram : TreeExpr 1 := listAppendProgram

theorem natAddProgram_executes (m n : Nat) :
    Eval natAddProgram (fun _ => .node (TreeCode.nat m) (TreeCode.nat n)) natAddProgram (TreeCode.nat (m + n)) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    exact .branchNode (.var _ _) (.branchLeaf (.var _ _) (.var _ _))
  | succ m ih =>
    rw [Nat.succ_add]
    apply Eval.branchNode (.var _ _)
    apply Eval.branchNode (.var _ _)
    exact .node (.var _ 1) (.recur (.node (.var _ 0) (.var _ 2)) ih)

def weightCall {n : Nat} (listMode : Bool) (source : TreeExpr n) : TreeExpr n :=
  .recur (.node (.literal (TreeFunction.boolean listMode)) source)

def weightPair {n : Nat} (a b : TreeExpr n) : TreeExpr n :=
  .node .leaf (.invoke natAddProgram (.node a b))

def bohmWeightProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 1)
    (.branch (.var 0) .leaf (dispatch (.var 1)
      [(TreeCode.nat 0, .literal (TreeCode.nat 1)),
       (TreeCode.nat 1, .literal (TreeCode.nat 1)),
       (TreeCode.nat 2, .branch (.var 0) .leaf
         (weightPair (weightCall false (.var 1)) (weightCall false (.var 0)))),
       (TreeCode.nat 3, .node .leaf (weightCall false (.var 0))),
       (TreeCode.nat 4, .node .leaf (weightCall false (.var 0))),
       (TreeCode.nat 5, .branch (.var 0) .leaf (.node .leaf (weightCall true (.var 0))))]))
    (.branch (.var 2) .leaf (weightPair (weightCall false (.var 1)) (weightCall true (.var 0)))))

theorem Eval.weightCall {program : TreeExpr 1} {m : Nat} {env : Fin m → QuotedTree}
    {source : TreeExpr m} {code value : QuotedTree} {listMode : Bool}
    (ht : Eval program env source code)
    (hr : Eval program (fun _ => .node (TreeFunction.boolean listMode) code) program value) :
    Eval program env (TreeExpr.weightCall listMode source) value :=
  .recur (.node (.literal _ _) ht) hr

theorem Eval.weightPair {program : TreeExpr 1} {m : Nat} {env : Fin m → QuotedTree}
    {a b : TreeExpr m} {x y : Nat} (ha : Eval program env a (TreeCode.nat x)) (hb : Eval program env b (TreeCode.nat y)) :
    Eval program env (TreeExpr.weightPair a b) (TreeCode.nat (x + y + 1)) :=
  .node (.leaf _) (.invoke (.node ha hb) (natAddProgram_executes x y))

mutual

theorem bohmWeightProgram_executes {n : Nat} (b : Bohm n) :
    Eval bohmWeightProgram (fun _ => .node .leaf (TreeCode.bohm b)) bohmWeightProgram (TreeCode.nat b.weight) :=
  match b with
  | .bot => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchLeaf (.var _ _)
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (selected := .literal (TreeCode.nat 1)) (by rfl) (.literal _ _)
  | .top => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchLeaf (.var _ _)
    apply Eval.branchNode (.var _ _)
    exact Eval.dispatch_lookup (.var _ _) (selected := .literal (TreeCode.nat 1)) (by rfl) (.literal _ _)
  | .join a b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchLeaf (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := .branch (.var 0) .leaf
      (weightPair (weightCall false (.var 1)) (weightCall false (.var 0)))) (by rfl)
    exact .branchNode (.var _ _) (.weightPair
      (.weightCall (.var _ _) (bohmWeightProgram_executes a))
      (.weightCall (.var _ _) (bohmWeightProgram_executes b)))
  | .lam b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchLeaf (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := .node .leaf (weightCall false (.var 0))) (by rfl)
    exact .node (.leaf _) (.weightCall (.var _ _) (bohmWeightProgram_executes b))
  | .kon b => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchLeaf (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := .node .leaf (weightCall false (.var 0))) (by rfl)
    exact .node (.leaf _) (.weightCall (.var _ _) (bohmWeightProgram_executes b))
  | .head v args => by
    apply Eval.branchNode (.var _ _)
    apply Eval.branchLeaf (.var _ _)
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (selected := .branch (.var 0) .leaf
      (.node .leaf (weightCall true (.var 0)))) (by rfl)
    exact .branchNode (.var _ _) (.node (.leaf _) (.weightCall (.var _ _) (bohmArgsWeightProgram_executes args)))

theorem bohmArgsWeightProgram_executes {n : Nat} (args : BohmArgs n) :
    Eval bohmWeightProgram (fun _ => .node (.node .leaf .leaf) (TreeCode.bohmArgs args)) bohmWeightProgram
      (TreeCode.nat args.weight) :=
  match args with
  | .nil => .branchNode (.var _ _) (.branchNode (.var _ _) (.branchLeaf (.var _ _) (.leaf _)))
  | .cons b bs => .branchNode (.var _ _) (.branchNode (.var _ _) (.branchNode (.var _ _)
      (.weightPair (.weightCall (.var _ _) (bohmWeightProgram_executes b))
        (.weightCall (.var _ _) (bohmArgsWeightProgram_executes bs)))))

end

end Hstar.TreeExpr
