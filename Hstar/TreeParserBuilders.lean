module

public import Hstar.TreeCode
public import Hstar.TreeFunctions

/-! # Scope-safe tree views and guards used by certificate parsing -/

@[expose] public section

namespace Hstar

namespace QuotedTree

def first : QuotedTree → QuotedTree
  | .leaf => .leaf
  | .node a _ => a

def second : QuotedTree → QuotedTree
  | .leaf => .leaf
  | .node _ b => b

def hasTag (k : Nat) (t : QuotedTree) : Bool := t.first == TreeCode.nat k

end QuotedTree

namespace TreeExpr

def triple {n : Nat} (a b c : TreeExpr n) : TreeExpr n := .node a (.node b c)

def guardTag {n : Nat} (k : Nat) (t body : TreeExpr n) : TreeExpr n :=
  choose (equal (left t) (.literal (TreeCode.nat k))) body .leaf

def guardEqual {n : Nat} (a b body : TreeExpr n) : TreeExpr n := choose (equal a b) body .leaf

theorem Eval.first {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {t : TreeExpr n} {x : QuotedTree} (ht : Eval program env t x) :
    Eval program env (left t) x.first := by
  cases x with
  | leaf => exact .branchLeaf ht (.leaf _)
  | node a b => exact .branchNode ht (.var _ _)

theorem Eval.second {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {t : TreeExpr n} {x : QuotedTree} (ht : Eval program env t x) :
    Eval program env (right t) x.second := by
  cases x with
  | leaf => exact .branchLeaf ht (.leaf _)
  | node a b => exact .branchNode ht (.var _ _)

theorem Eval.triple {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {a b c : TreeExpr n} {x y z : QuotedTree}
    (ha : Eval program env a x) (hb : Eval program env b y) (hc : Eval program env c z) :
    Eval program env (TreeExpr.triple a b c) (.node x (.node y z)) := .node ha (.node hb hc)

theorem Eval.guardTag {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {k : Nat} {t body : TreeExpr n} {x value : QuotedTree}
    (ht : Eval program env t x) (hb : Eval program env body value) :
    Eval program env (TreeExpr.guardTag k t body) (if x.hasTag k then value else .leaf) :=
  .choose_bool (.equal (.first ht) (.literal _ _)) hb (.leaf _)

theorem Eval.guardEqual {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {a b body : TreeExpr n} {x y value : QuotedTree}
    (ha : Eval program env a x) (hb : Eval program env b y) (hc : Eval program env body value) :
    Eval program env (TreeExpr.guardEqual a b body) (if x == y then value else .leaf) :=
  .choose_bool (.equal ha hb) hc (.leaf _)

end TreeExpr
end Hstar
