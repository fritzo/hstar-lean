module

public import Hstar.TreeFunctions
public import Hstar.TreeCode

/-! # Explicit option sequencing for tree parsers -/

@[expose] public section

namespace Hstar

namespace TreeCode

def optional {α : Type} (encode : α → QuotedTree) : Option α → QuotedTree
  | none => .leaf
  | some x => .node .leaf (encode x)

def pairOptions (k : Nat) (a b : Option QuotedTree) : Option QuotedTree :=
  match a, b with
  | some a, some b => some (tag k (.node a b))
  | _, _ => none

def mapOption (k : Nat) : QuotedTree → QuotedTree
  | .leaf => .leaf
  | .node _ x => .node .leaf (tag k x)

def attachOption (k : Nat) (head : QuotedTree) : QuotedTree → QuotedTree
  | .leaf => .leaf
  | .node _ tail => .node .leaf (tag k (.node head tail))

def mergeOptionValues : QuotedTree → QuotedTree → QuotedTree
  | .node _ a, .node _ b => .node .leaf (.node a b)
  | _, _ => .leaf

def mergeOptions (k : Nat) : QuotedTree → QuotedTree → QuotedTree
  | .node _ a, .node _ b => .node .leaf (tag k (.node a b))
  | _, _ => .leaf

theorem mergeOptions_optional (k : Nat) (a b : Option QuotedTree) :
    mergeOptions k (optional id a) (optional id b) = optional id (pairOptions k a b) := by
  cases a <;> cases b <;> rfl

end TreeCode

namespace TreeExpr

def attachOption {n : Nat} (k : Nat) (head body : TreeExpr n) : TreeExpr n :=
  bindOption body (some (.node (.literal (TreeCode.nat k)) (.node (head.rename Fin.succ) (.var 0))))

theorem Eval.attachOption {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {k : Nat} {a b : TreeExpr n} {x y : QuotedTree}
    (ha : Eval program env a x) (hb : Eval program env b y) :
    Eval program env (TreeExpr.attachOption k a b) (TreeCode.attachOption k x y) := by
  cases y with
  | leaf => exact .bindOption_none hb
  | node mark y => exact .bindOption_some hb (.node (.leaf _) (.node (.literal _ _)
      (.node (ha.rename Fin.succ (Fin.cases y env) (fun _ => rfl)) (.var _ 0))))

def pairOptionValues {n : Nat} (a b : TreeExpr n) : TreeExpr n :=
  bindOption a (bindOption (b.rename Fin.succ) (some (.node (.var 1) (.var 0))))

theorem Eval.pairOptionValues_raw {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {a b : TreeExpr n} {x y : QuotedTree} (ha : Eval program env a x) (hb : Eval program env b y) :
    Eval program env (TreeExpr.pairOptionValues a b) (TreeCode.mergeOptionValues x y) := by
  cases x with
  | leaf => exact .bindOption_none ha
  | node mark x =>
    apply Eval.bindOption_some ha
    have hb' := hb.rename Fin.succ (Fin.cases x env) (fun _ => rfl)
    cases y with
    | leaf => exact .bindOption_none hb'
    | node mark' y => exact .bindOption_some hb' (.node (.leaf _) (.node (.var _ _) (.var _ _)))

theorem Eval.consOption {α : Type} {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {a b : TreeExpr n} (encode : α → QuotedTree) {x : Option α} {xs : Option (List α)}
    (ha : Eval program env a (TreeCode.optional encode x))
    (hb : Eval program env b (TreeCode.optional (TreeCode.list encode) xs)) :
    Eval program env (pairOptionValues a b)
      (TreeCode.optional (TreeCode.list encode) (do return (← x) :: (← xs))) := by
  cases x with
  | none => exact .bindOption_none ha
  | some x =>
    apply Eval.bindOption_some ha
    have hb' := hb.rename Fin.succ (Fin.cases (encode x) env) (fun _ => rfl)
    cases xs with
    | none => exact .bindOption_none hb'
    | some xs => exact .bindOption_some hb' (.node (.leaf _) (.node (.var _ _) (.var _ _)))

def taggedOption {n : Nat} (k : Nat) (t : TreeExpr n) : TreeExpr n :=
  bindOption t (some (.node (.literal (TreeCode.nat k)) (.var 0)))

theorem Eval.taggedOption {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {k : Nat} {t : TreeExpr n} {x : QuotedTree} (ht : Eval program env t x) :
    Eval program env (TreeExpr.taggedOption k t) (TreeCode.mapOption k x) := by
  cases x with
  | leaf => exact .bindOption_none ht
  | node mark x => exact .bindOption_some ht (.node (.leaf _) (.node (.literal _ _) (.var _ _)))

def taggedPairOptions {n : Nat} (k : Nat) (a b : TreeExpr n) : TreeExpr n :=
  bindOption a (bindOption (b.rename Fin.succ)
    (some (.node (.literal (TreeCode.nat k)) (.node (.var 1) (.var 0)))))

theorem Eval.taggedPairOptions {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {k : Nat} {a b : TreeExpr n} {x y : Option QuotedTree}
    (ha : Eval program env a (TreeCode.optional id x))
    (hb : Eval program env b (TreeCode.optional id y)) :
    Eval program env (TreeExpr.taggedPairOptions k a b)
      (TreeCode.optional id (TreeCode.pairOptions k x y)) := by
  cases x with
  | none => exact .bindOption_none ha
  | some x =>
    apply Eval.bindOption_some ha
    have hb' := hb.rename Fin.succ (Fin.cases x env) (fun _ => rfl)
    cases y with
    | none => exact .bindOption_none hb'
    | some y =>
      apply Eval.bindOption_some hb'
      exact .node (.leaf _) (.node (.literal _ _) (.node (.var _ _) (.var _ _)))

theorem Eval.taggedPairOptions_raw {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {k : Nat} {a b : TreeExpr n} {x y : QuotedTree}
    (ha : Eval program env a x) (hb : Eval program env b y) :
    Eval program env (TreeExpr.taggedPairOptions k a b) (TreeCode.mergeOptions k x y) := by
  cases x with
  | leaf => exact .bindOption_none ha
  | node mark x =>
    apply Eval.bindOption_some ha
    have hb' := hb.rename Fin.succ (Fin.cases x env) (fun _ => rfl)
    cases y with
    | leaf => exact .bindOption_none hb'
    | node mark' y =>
      apply Eval.bindOption_some hb'
      exact .node (.leaf _) (.node (.literal _ _) (.node (.var _ _) (.var _ _)))

end TreeExpr
end Hstar
