module

public import Hstar.TreeSyntax

/-!
# Verified finite tree functions

A realizer contains an actual first-order program and a finite execution
for every input. Closure operations compile programs explicitly.
-/

@[expose] public section

namespace Hstar

structure TreeFunction (f : QuotedTree → QuotedTree) where
  program : TreeExpr 1
  executes : ∀ x, TreeExpr.Eval program (fun _ => x) program (f x)

namespace TreeFunction

open TreeExpr

def identity : TreeFunction id := ⟨.var 0, fun _ => .var _ _⟩

def constant (t : QuotedTree) : TreeFunction (fun _ => t) := ⟨.literal t, fun _ => .literal _ _⟩

def comp {f g : QuotedTree → QuotedTree} (F : TreeFunction f) (G : TreeFunction g) :
    TreeFunction (fun x => f (g x)) where
  program := .invoke F.program (.invoke G.program (.var 0))
  executes x := .invoke (.invoke (.var _ _) (G.executes x)) (F.executes (g x))

def node {f g : QuotedTree → QuotedTree} (F : TreeFunction f) (G : TreeFunction g) :
    TreeFunction (fun x => .node (f x) (g x)) where
  program := .node (.invoke F.program (.var 0)) (.invoke G.program (.var 0))
  executes x := .node (.invoke (.var _ _) (F.executes x)) (.invoke (.var _ _) (G.executes x))

def left : TreeFunction (fun t => match t with | .leaf => .leaf | .node a _ => a) where
  program := .branch (.var 0) .leaf (.var 1)
  executes x := by
    cases x with
    | leaf => exact .branchLeaf (.var _ _) (.leaf _)
    | node a b => exact .branchNode (.var _ _) (.var _ _)

def right : TreeFunction (fun t => match t with | .leaf => .leaf | .node _ b => b) where
  program := .branch (.var 0) .leaf (.var 0)
  executes x := by
    cases x with
    | leaf => exact .branchLeaf (.var _ _) (.leaf _)
    | node a b => exact .branchNode (.var _ _) (.var _ _)

theorem realizes {f : QuotedTree → QuotedTree} (F : TreeFunction f) (x : QuotedTree) :
    Observation.Behavior.app (Algebra.denote (Term.treeProgram F.program))
      (Observation.Behavior.quoteTree x) = Observation.Behavior.quoteTree (f x) :=
  TreeExpr.realizes (F.executes x)

def congr {f g : QuotedTree → QuotedTree} (F : TreeFunction f) (h : ∀ x, f x = g x) :
    TreeFunction g := ⟨F.program, fun x => (h x) ▸ F.executes x⟩

/-- Every node is a true tag; fields of the test result are ignored. -/
def choose {test yes no : QuotedTree → QuotedTree}
    (T : TreeFunction test) (Y : TreeFunction yes) (N : TreeFunction no) :
    TreeFunction (fun x => match test x with | .leaf => no x | .node _ _ => yes x) where
  program := TreeExpr.choose (.invoke T.program (.var 0))
    (.invoke Y.program (.var 0)) (.invoke N.program (.var 0))
  executes x := by
    have ht := T.executes x
    cases he : test x with
    | leaf =>
      rw [he] at ht
      exact .choose_false (.invoke (.var _ _) ht) (.invoke (.var _ _) (N.executes x))
    | node a b =>
      rw [he] at ht
      exact .choose_true (.invoke (.var _ _) ht) (.invoke (.var _ _) (Y.executes x))

end TreeFunction

namespace TreeExpr.Eval

theorem env_congr {program : TreeExpr 1} {n : Nat} {env env' : Fin n → QuotedTree}
    {e : TreeExpr n} {value : QuotedTree} (h : TreeExpr.Eval program env e value)
    (he : ∀ i, env i = env' i) : TreeExpr.Eval program env' e value := by
  have : env = env' := funext he
  subst env'
  exact h

end TreeExpr.Eval

namespace TreeFunction

open TreeExpr

/-- The quoted Boolean representation is leaf=false and node(leaf,leaf)=true. -/
def boolean : Bool → QuotedTree
  | false => .leaf
  | true => .node .leaf .leaf

/-- Equality tests both subtrees. The recursive argument is a pair of trees. -/
def equalityProgram : TreeExpr 1 :=
  .branch (.var 0) (.literal (boolean false))
    (.branch (.var 1)
      (.branch (.var 0) (.literal (boolean true)) (.literal (boolean false)))
      (.branch (.var 2) (.literal (boolean false))
        (.branch (.recur (.node (.var 3) (.var 1))) (.literal (boolean false))
          (.recur (.node (.var 4) (.var 2))))))

private theorem node_beq (a b c d : QuotedTree) :
    ((QuotedTree.node a c) == (.node b d)) = ((a == b) && (c == d)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true, QuotedTree.node.injEq]

private theorem equality_executes (a b : QuotedTree) :
    Eval equalityProgram (fun _ => .node a b) equalityProgram (boolean (a == b)) := by
  induction a generalizing b with
  | leaf =>
    cases b with
    | leaf => exact .branchNode (.var _ _) (.branchLeaf (.var _ _) (.branchLeaf (.var _ _) (.literal _ _)))
    | node b c => exact .branchNode (.var _ _) (.branchLeaf (.var _ _) (.branchNode (.var _ _) (.literal _ _)))
  | node a c ha hc =>
    cases b with
    | leaf => exact .branchNode (.var _ _) (.branchNode (.var _ _) (.branchLeaf (.var _ _) (.literal _ _)))
    | node b d =>
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      apply Eval.branchNode (.var _ _)
      have hab := ha b
      have hcd := hc d
      cases he : a == b with
      | false =>
        have hab' : Eval equalityProgram (fun _ => .node a b) equalityProgram .leaf := by
          simpa only [he, boolean] using hab
        apply Eval.branchLeaf (.recur (.node (.var _ _) (.var _ _)) hab')
        rw [node_beq, he]
        exact .literal _ _
      | true =>
        have hab' : Eval equalityProgram (fun _ => .node a b) equalityProgram (.node .leaf .leaf) := by
          simpa only [he, boolean] using hab
        apply Eval.branchNode (.recur (.node (.var _ _) (.var _ _)) hab')
        rw [node_beq, he, Bool.true_and]
        exact .recur (.node (.var _ _) (.var _ _)) hcd

def equality : TreeFunction (fun t => match t with
    | .leaf => boolean false
    | .node a b => boolean (a == b)) where
  program := equalityProgram
  executes x := by
    cases x with
    | leaf => exact .branchLeaf (.var _ _) (.literal _ _)
    | node a b => exact equality_executes a b


end TreeFunction
namespace TreeExpr

def equal {n : Nat} (a b : TreeExpr n) : TreeExpr n :=
  .invoke TreeFunction.equalityProgram (.node a b)

theorem Eval.equal {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {a b : TreeExpr n} {x y : QuotedTree} (ha : Eval program env a x) (hb : Eval program env b y) :
    Eval program env (equal a b) (TreeFunction.boolean (x == y)) :=
  .invoke (.node ha hb) (TreeFunction.equality.executes (.node x y))

theorem Eval.choose_bool {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {test yes no : TreeExpr n} {b : Bool} {y z : QuotedTree}
    (ht : Eval program env test (TreeFunction.boolean b))
    (hy : Eval program env yes y) (hn : Eval program env no z) :
    Eval program env (choose test yes no) (if b then y else z) := by
  cases b with
  | false => exact .choose_false ht hn
  | true => exact .choose_true ht hy

end TreeExpr
end Hstar
