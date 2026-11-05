module

public import Hstar.QuotedTree
public import Hstar.OptimizedAbstraction
public import Hstar.LeastFixedPoint
import Mathlib.Tactic.Widget.Calc

/-!
# First-order recursive programs on quoted trees

A finite tree program compiles to finite SKJ. Correctness is proved for
finite evaluation derivations; later checker code must additionally prove
that its required inputs have such derivations. There is no assumption
that arbitrary Lean functions have SKJ realizers.
-/

@[expose] public section

namespace Hstar

inductive TreeExpr : Nat → Type where
  | var {n : Nat} : Fin n → TreeExpr n
  | leaf {n : Nat} : TreeExpr n
  | literal {n : Nat} : QuotedTree → TreeExpr n
  | letE {n : Nat} : TreeExpr n → TreeExpr (n + 1) → TreeExpr n
  | node {n : Nat} : TreeExpr n → TreeExpr n → TreeExpr n
  | branch {n : Nat} : TreeExpr n → TreeExpr n → TreeExpr (n + 2) → TreeExpr n
  | recur {n : Nat} : TreeExpr n → TreeExpr n
  | invoke {n : Nat} : TreeExpr 1 → TreeExpr n → TreeExpr n

namespace TreeExpr

/-- Abstract index zero while retaining the separate recursive-function
variable. The input context is outside that recursive variable in syntax. -/
def abstractArg {n : Nat} (body : Expr (Option (Fin (n + 1)))) : Expr (Option (Fin n)) :=
  (body.rename (fun v => match v with
    | none => some none
    | some i => Fin.cases none (fun j => some (some j)) i)).abstractOptimized

def closeRecursive (body : Expr (Option (Fin 1))) : Term := Expr.close
  ((body.rename (fun v => match v with
    | none => some none
    | some _ => none)).abstractOptimized.abstractOptimized)

def compile {n : Nat} : TreeExpr n → Expr (Option (Fin n))
  | .var v => .var (some v)
  | .leaf => .const .k
  | .literal t => .const (Term.quoteTree t)
  | .letE a b => .app (abstractArg b.compile) a.compile
  | .node a b => .app (.app (.const .quotedNode) a.compile) b.compile
  | .branch t z b => .app (.app t.compile z.compile) (abstractArg (abstractArg b.compile))
  | .recur t => .app (.var none) t.compile
  | .invoke body t => .app (.const (.app .leastFixedPoint (closeRecursive body.compile))) t.compile

inductive Eval : (program : TreeExpr 1) → {n : Nat} → (Fin n → QuotedTree) → TreeExpr n → QuotedTree → Prop where
  | var {program : TreeExpr 1} {n : Nat} (env : Fin n → QuotedTree) (v : Fin n) :
      Eval program env (.var v) (env v)
  | leaf {program : TreeExpr 1} {n : Nat} (env : Fin n → QuotedTree) : Eval program env .leaf .leaf
  | literal {program : TreeExpr 1} {n : Nat} (env : Fin n → QuotedTree) (t : QuotedTree) :
      Eval program env (.literal t) t
  | letE {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
      {a : TreeExpr n} {b : TreeExpr (n + 1)} {x value : QuotedTree} :
      Eval program env a x → Eval program (Fin.cases x env) b value → Eval program env (.letE a b) value
  | node {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree} {a b : TreeExpr n} {x y : QuotedTree} :
      Eval program env a x → Eval program env b y → Eval program env (.node a b) (.node x y)
  | branchLeaf {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
      {t z : TreeExpr n} {b : TreeExpr (n + 2)} {value : QuotedTree} :
      Eval program env t .leaf → Eval program env z value → Eval program env (.branch t z b) value
  | branchNode {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
      {t z : TreeExpr n} {b : TreeExpr (n + 2)} {x y value : QuotedTree} :
      Eval program env t (.node x y) → Eval program (Fin.cases y (Fin.cases x env)) b value →
        Eval program env (.branch t z b) value
  | recur {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
      {t : TreeExpr n} {x value : QuotedTree} :
      Eval program env t x → Eval program (fun _ => x) program value → Eval program env (.recur t) value
  | invoke {program body : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
      {t : TreeExpr n} {x value : QuotedTree} :
      Eval program env t x → Eval body (fun _ => x) body value → Eval program env (.invoke body t) value

end TreeExpr

namespace Term

def treeProgramStep (body : TreeExpr 1) : Term := TreeExpr.closeRecursive body.compile

def treeProgram (body : TreeExpr 1) : Term := .app .leastFixedPoint (treeProgramStep body)

end Term

open Observation (Behavior)

namespace TreeExpr

def valueEnv {n : Nat} (recursive : Behavior) (env : Fin n → Behavior) : Option (Fin n) → Behavior
  | none => recursive
  | some i => env i

def denote {n : Nat} (e : TreeExpr n) (recursive : Behavior) (env : Fin n → Behavior) : Behavior :=
  Algebra.eval (valueEnv recursive env) e.compile

theorem abstractArg_apply {n : Nat} (body : Expr (Option (Fin (n + 1))))
    (recursive : Behavior) (env : Fin n → Behavior) (x : Behavior) :
    Observation.Behavior.app (Algebra.eval (valueEnv recursive env) (abstractArg body)) x =
      Algebra.eval (valueEnv recursive (Fin.cases x env)) body := by
  change Algebra.app (Algebra.eval (valueEnv recursive env) (abstractArg body)) x = _
  rw [abstractArg, Algebra.abstractOptimized_apply, Algebra.eval_rename]
  congr 1
  funext v
  cases v with
  | none => rfl
  | some i => exact Fin.cases rfl (fun _ => rfl) i

theorem denote_var {n : Nat} (v : Fin n) (recursive : Behavior) (env : Fin n → Behavior) :
    (TreeExpr.var v).denote recursive env = env v := rfl

theorem denote_leaf {n : Nat} (recursive : Behavior) (env : Fin n → Behavior) :
    (TreeExpr.leaf : TreeExpr n).denote recursive env = Observation.Behavior.quoteTree .leaf := rfl

theorem denote_node {n : Nat} (a b : TreeExpr n) (recursive : Behavior) (env : Fin n → Behavior) :
    (TreeExpr.node a b).denote recursive env =
      Observation.Behavior.quotedNode (a.denote recursive env) (b.denote recursive env) := rfl

theorem denote_recur {n : Nat} (t : TreeExpr n) (recursive : Behavior) (env : Fin n → Behavior) :
    (TreeExpr.recur t).denote recursive env = Observation.Behavior.app recursive (t.denote recursive env) := rfl

end TreeExpr

namespace Observation.Behavior

def treeProgram (body : TreeExpr 1) : Behavior := fixed (Algebra.denote (Term.treeProgramStep body))

theorem treeProgramStep_apply (body : TreeExpr 1) (recursive x : Behavior) :
    app (app (Algebra.denote (Term.treeProgramStep body)) recursive) x =
      body.denote recursive (fun _ => x) := by
  change Algebra.app (Algebra.app (Algebra.denote (Term.treeProgramStep body)) recursive) x = _
  rw [Term.treeProgramStep, TreeExpr.closeRecursive, Algebra.denote_close, Algebra.abstractOptimized_apply, Algebra.abstractOptimized_apply,
    Algebra.eval_rename]
  congr 1
  funext v
  cases v <;> rfl

theorem treeProgram_apply (body : TreeExpr 1) (x : Behavior) :
    app (treeProgram body) x = body.denote (treeProgram body) (fun _ => x) := by
  calc
    app (treeProgram body) x = app (app (Algebra.denote (Term.treeProgramStep body)) (treeProgram body)) x :=
      congrArg (fun f => app f x) (fixed_unfold _)
    _ = _ := treeProgramStep_apply body _ x

theorem denote_treeProgram (body : TreeExpr 1) :
    (Algebra.denote (Term.treeProgram body) : Behavior) = treeProgram body := leastFixedPoint_apply _

end Observation.Behavior

namespace TreeExpr

theorem eval_sound {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {e : TreeExpr n} {value : QuotedTree} (h : Eval program env e value) :
    e.denote (Observation.Behavior.treeProgram program) (fun i => Observation.Behavior.quoteTree (env i)) =
      Observation.Behavior.quoteTree value := by
  induction h with
  | var => rfl
  | leaf => rfl
  | literal => rfl
  | @letE program n env a b x value ha hb ia ib =>
    change Observation.Behavior.app (Algebra.eval (valueEnv _ _) (abstractArg b.compile))
      (a.denote _ _) = _
    rw [ia, abstractArg_apply]
    have he : (fun i => Observation.Behavior.quoteTree (Fin.cases x env i)) =
        Fin.cases (Observation.Behavior.quoteTree x) (fun i => Observation.Behavior.quoteTree (env i)) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [← he]
    exact ib
  | node ha hb ia ib =>
    rw [denote_node, ia, ib, ← Observation.Behavior.quoteTree_node]
  | branchLeaf ht hz it iz =>
    change Observation.Behavior.app (Observation.Behavior.app (denote _ _ _) (denote _ _ _)) _ = _
    rw [it, Observation.Behavior.quotedLeaf_apply]
    exact iz
  | @branchNode program k env t z b x y value ht hb it ib =>
    change Observation.Behavior.app (Observation.Behavior.app (denote t _ _) (denote z _ _))
      (Algebra.eval (valueEnv _ _) (abstractArg (abstractArg b.compile))) = _
    rw [it, Observation.Behavior.quoteTree_node, Observation.Behavior.quotedNode_apply,
      abstractArg_apply, abstractArg_apply]
    have he : (fun i => Observation.Behavior.quoteTree (Fin.cases y (Fin.cases x env) i)) =
        Fin.cases (Observation.Behavior.quoteTree y)
          (Fin.cases (Observation.Behavior.quoteTree x) (fun i => Observation.Behavior.quoteTree (env i))) := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
    rw [← he]
    exact ib
  | recur ht hb it ib =>
    rw [denote_recur, it, Observation.Behavior.treeProgram_apply]
    exact ib
  | invoke ht hb it ib =>
    change Observation.Behavior.app (Algebra.denote (Term.treeProgram _)) (denote _ _ _) = _
    rw [it, Observation.Behavior.denote_treeProgram, Observation.Behavior.treeProgram_apply]
    exact ib

/-- Every proved finite execution of a tree program is realized by its
explicit finite SKJ compilation. -/
theorem realizes {program : TreeExpr 1} {x y : QuotedTree}
    (h : Eval program (fun _ => x) program y) :
    Observation.Behavior.app (Algebra.denote (Term.treeProgram program))
      (Observation.Behavior.quoteTree x) = Observation.Behavior.quoteTree y := by
  rw [Observation.Behavior.denote_treeProgram, Observation.Behavior.treeProgram_apply]
  exact eval_sound h

end TreeExpr
end Hstar
