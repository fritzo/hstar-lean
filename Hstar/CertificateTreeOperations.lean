module

public import Hstar.ProjectionCompositionTreeProgram
public import Hstar.MaskChain
public import Hstar.WideMasks
public import Hstar.TreeParserBuilders

/-! # Finite syntax operations used by normalization-rule validation -/

@[expose] public section

namespace Hstar.TreeExpr

def listLengthProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.node .leaf (.recur (.var 0)))

theorem listLengthProgram_executes {α : Type} (encode : α → QuotedTree) (xs : List α) :
    Eval listLengthProgram (fun _ => TreeCode.list encode xs) listLengthProgram (TreeCode.nat xs.length) := by
  induction xs with
  | nil => exact .branchLeaf (.var _ _) (.leaf _)
  | cons x xs ih => exact .branchNode (.var _ _) (.node (.leaf _) (.recur (.var _ _) ih))

def listAppendProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 1) (.var 0)
    (.node (.var 1) (.recur (.node (.var 0) (.var 2)))))

theorem listAppendProgram_executes {α : Type} (encode : α → QuotedTree) (xs ys : List α) :
    Eval listAppendProgram (fun _ => .node (TreeCode.list encode xs) (TreeCode.list encode ys))
      listAppendProgram (TreeCode.list encode (xs ++ ys)) := by
  induction xs with
  | nil => exact .branchNode (.var _ _) (.branchLeaf (.var _ _) (.var _ _))
  | cons x xs ih => exact .branchNode (.var _ _) (.branchNode (.var _ _)
      (.node (.var _ _) (.recur (.node (.var _ _) (.var _ _)) ih)))

def programAppsProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 0) (.var 1)
    (.recur (.node (.node (.literal (TreeCode.nat 3)) (.node (.var 3) (.var 1))) (.var 0))))

theorem programAppsProgram_executes {n : Nat} (f : CutProgram n) (xs : List (CutProgram n)) :
    Eval programAppsProgram (fun _ => .node (TreeCode.program f) (TreeCode.list TreeCode.program xs))
      programAppsProgram (TreeCode.program (f.apps xs)) := by
  induction xs generalizing f with
  | nil => exact .branchNode (.var _ _) (.branchLeaf (.var _ _) (.var _ _))
  | cons x xs ih => exact .branchNode (.var _ _) (.branchNode (.var _ _)
      (.recur (.node (.node (.literal _ _) (.node (.var _ _) (.var _ _))) (.var _ _)) (ih (.app f x))))

def programChainProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 1) (.var 0)
    (.node (.literal (TreeCode.nat 7)) (.node (.var 1) (.recur (.node (.var 0) (.var 2))))))

theorem programChainProgram_executes {n : Nat} (ps : List EtaProjection) (t : CutProgram n) :
    Eval programChainProgram (fun _ => .node (TreeCode.list TreeCode.projection ps) (TreeCode.program t))
      programChainProgram (TreeCode.program (CutProgram.chain ps t)) := by
  induction ps with
  | nil => exact .branchNode (.var _ _) (.branchLeaf (.var _ _) (.var _ _))
  | cons p ps ih => exact .branchNode (.var _ _) (.branchNode (.var _ _)
      (.node (.literal _ _) (.node (.var _ _) (.recur (.node (.var _ _) (.var _ _)) ih))))

def projectionChainProgram : TreeExpr 1 :=
  .branch (.var 0) (.literal (TreeCode.projection .identity))
    (.invoke projectionComposeProgram (.node (.var 1) (.recur (.var 0))))

theorem projectionChainProgram_executes (ps : List EtaProjection) :
    Eval projectionChainProgram (fun _ => TreeCode.list TreeCode.projection ps) projectionChainProgram
      (TreeCode.projection (MaskChain.projection ps)) := by
  induction ps with
  | nil => exact .branchLeaf (.var _ _) (.literal _ _)
  | cons p ps ih =>
    exact .branchNode (.var _ _)
      (.invoke (.node (.var _ _) (.recur (.var _ _) ih)) (projectionComposeProgram_executes p _))

def botMaskProgram : TreeExpr 1 :=
  .branch (.var 0) (.literal (TreeCode.projection .identity))
    (.node (.literal (TreeCode.nat 3)) (.node (.literal (TreeCode.projection .bot)) (.recur (.var 0))))

theorem botMaskProgram_executes (n : Nat) :
    Eval botMaskProgram (fun _ => TreeCode.nat n) botMaskProgram (TreeCode.projection (.botMask n)) := by
  induction n with
  | zero => exact .branchLeaf (.var _ _) (.literal _ _)
  | succ n ih => exact .branchNode (.var _ _) (.node (.literal _ _) (.node (.literal _ _) (.recur (.var _ _) ih)))

def lengthLEProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.branch (.var 1) (.literal (TreeFunction.boolean true))
    (.branch (.var 2) .leaf (.recur (.node (.var 2) (.var 0)))))

theorem lengthLEProgram_executes {α β : Type} (encode : α → QuotedTree) (encode' : β → QuotedTree)
    (xs : List α) (ys : List β) :
    Eval lengthLEProgram (fun _ => .node (TreeCode.list encode xs) (TreeCode.list encode' ys)) lengthLEProgram
      (TreeFunction.boolean (decide (xs.length ≤ ys.length))) := by
  induction xs generalizing ys with
  | nil =>
    simpa only [lengthLEProgram, List.length_nil, Nat.zero_le, decide_true] using
      Eval.branchNode (Eval.var _ _) (Eval.branchLeaf (Eval.var _ _) (Eval.literal _ (TreeFunction.boolean true)))
  | cons x xs ih =>
    cases ys with
    | nil => exact .branchNode (.var _ _) (.branchNode (.var _ _) (.branchLeaf (.var _ _) (.leaf _)))
    | cons y ys =>
      simpa only [lengthLEProgram, List.length_cons, Nat.add_le_add_iff_right] using
        (Eval.branchNode (Eval.var _ _) (Eval.branchNode (Eval.var _ _) (Eval.branchNode (Eval.var _ _)
          (Eval.recur (Eval.node (Eval.var _ _) (Eval.var _ _)) (ih ys)))))

def lengthEQProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf
    (.branch (.var 1) (.branch (.var 0) (.literal (TreeFunction.boolean true)) .leaf)
      (.branch (.var 2) .leaf (.recur (.node (.var 2) (.var 0)))))

theorem lengthEQProgram_executes {α β : Type} (encode : α → QuotedTree) (encode' : β → QuotedTree)
    (xs : List α) (ys : List β) :
    Eval lengthEQProgram (fun _ => .node (TreeCode.list encode xs) (TreeCode.list encode' ys)) lengthEQProgram
      (TreeFunction.boolean (decide (xs.length = ys.length))) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .branchNode (.var _ _) (.branchLeaf (.var _ _) (.branchLeaf (.var _ _) (.literal _ _)))
    | cons y ys => exact .branchNode (.var _ _) (.branchLeaf (.var _ _) (.branchNode (.var _ _) (.leaf _)))
  | cons x xs ih =>
    cases ys with
    | nil => exact .branchNode (.var _ _) (.branchNode (.var _ _) (.branchLeaf (.var _ _) (.leaf _)))
    | cons y ys =>
      simpa only [lengthEQProgram, List.length_cons, Nat.add_left_inj] using
        (Eval.branchNode (Eval.var _ _) (Eval.branchNode (Eval.var _ _) (Eval.branchNode (Eval.var _ _)
          (Eval.recur (Eval.node (Eval.var _ _) (Eval.var _ _)) (ih ys)))))

private def zeroValues (last : QuotedTree) : List (QuotedTree × QuotedTree) :=
  [(TreeCode.nat 0, .leaf), (TreeCode.nat 1, TreeFunction.boolean true), (TreeCode.nat 2, .leaf),
   (TreeCode.nat 3, .leaf), (TreeCode.nat 4, .leaf), (TreeCode.nat 5, .leaf), (TreeCode.nat 6, .leaf),
   (TreeCode.nat 7, last)]

def isZeroProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (dispatch (.var 1)
    [(TreeCode.nat 0, .leaf), (TreeCode.nat 1, .literal (TreeFunction.boolean true)), (TreeCode.nat 2, .leaf),
     (TreeCode.nat 3, .leaf), (TreeCode.nat 4, .leaf), (TreeCode.nat 5, .leaf), (TreeCode.nat 6, .leaf),
     (TreeCode.nat 7, guardTag 0 (left (.var 0)) (.literal (TreeFunction.boolean true)))])

private theorem isZeroProgram_node (key payload : QuotedTree) :
    Eval isZeroProgram (fun _ => .node key payload) isZeroProgram
      (dispatchValue key (zeroValues (if payload.first.hasTag 0 then TreeFunction.boolean true else .leaf))) := by
  apply Eval.branchNode (.var _ _)
  apply Eval.dispatch (.var _ _) _ (.leaf _)
  exact .cons ⟨rfl, .leaf _⟩ (.cons ⟨rfl, .literal _ _⟩ (.cons ⟨rfl, .leaf _⟩
    (.cons ⟨rfl, .leaf _⟩ (.cons ⟨rfl, .leaf _⟩ (.cons ⟨rfl, .leaf _⟩ (.cons ⟨rfl, .leaf _⟩
      (.cons ⟨rfl, .guardTag (.first (.var _ _)) (.literal _ _)⟩ .nil)))))))

theorem isZeroProgram_executes {n : Nat} (t : CutProgram n) :
    Eval isZeroProgram (fun _ => TreeCode.program t) isZeroProgram (TreeFunction.boolean t.isZero) := by
  cases t <;> try exact isZeroProgram_node _ _
  rename_i p b
  cases p <;> exact isZeroProgram_node _ _

def allZeroesProgram : TreeExpr 1 :=
  .branch (.var 0) (.literal (TreeFunction.boolean true))
    (choose (.invoke isZeroProgram (.var 1)) (.recur (.var 0)) .leaf)

theorem allZeroesProgram_executes {n : Nat} (xs : List (CutProgram n)) :
    Eval allZeroesProgram (fun _ => TreeCode.list TreeCode.program xs) allZeroesProgram
      (TreeFunction.boolean (xs.all CutProgram.isZero)) := by
  induction xs with
  | nil => exact .branchLeaf (.var _ _) (.literal _ _)
  | cons x xs ih =>
    apply Eval.branchNode (.var _ _)
    have hz := isZeroProgram_executes x
    cases h : x.isZero with
    | false =>
      rw [h] at hz
      simpa only [List.all_cons, h, Bool.false_and, TreeFunction.boolean] using
        (Eval.choose_false (Eval.invoke (Eval.var _ _) hz) (Eval.leaf _))
    | true =>
      rw [h] at hz
      simpa only [List.all_cons, h, Bool.true_and] using
        (Eval.choose_true (Eval.invoke (Eval.var _ _) hz) (Eval.recur (Eval.var _ _) ih))

end Hstar.TreeExpr
