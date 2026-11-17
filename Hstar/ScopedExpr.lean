module

public import Hstar.TreeCode
public import Hstar.OptimizedAbstraction

/-! # Scoped semantic expressions for finite interpreters

These are builders for the existing open SKJ expressions, not additional
semantic primitives. Lambda compilation uses the verified bracket abstraction.
Scott case analysis may return arbitrary behaviors, including functions.
-/

@[expose] public section

namespace Hstar.Expr

open Observation (Behavior)

def bindFin {n : Nat} (body : Expr (Fin (n + 1))) : Expr (Fin n) :=
  (body.rename LambdaKappa.unbind).abstractOptimized

def closeFin (body : Expr (Fin 0)) : Term := (body.rename Fin.elim0).close

def treeCase {n : Nat} (test zero : Expr (Fin n)) (node : Expr (Fin (n + 2))) : Expr (Fin n) :=
  .app (.app test zero) node.bindFin.bindFin

def treeLeft {n : Nat} (test : Expr (Fin n)) : Expr (Fin n) := treeCase test (.const .bottom) (.var 1)

def treeRight {n : Nat} (test : Expr (Fin n)) : Expr (Fin n) := treeCase test (.const .bottom) (.var 0)

def natCases {n : Nat} (test : Expr (Fin n)) (cases : List (Expr (Fin n)))
    (fallback : Expr (Fin n)) : Expr (Fin n) :=
  match cases with
  | [] => fallback
  | zero :: rest => treeCase test zero
      (natCases (.var 0) (rest.map (rename (fun i => i.succ.succ))) (fallback.rename (fun i => i.succ.succ)))
termination_by cases.length

theorem eval_bindFin_apply {n : Nat} (body : Expr (Fin (n + 1))) (env : Fin n → Behavior) (x : Behavior) :
    Observation.Behavior.app (Algebra.eval env body.bindFin) x = Algebra.eval (Fin.cases x env) body := by
  change Algebra.app (Algebra.eval env _) x = _
  rw [bindFin, Algebra.abstractOptimized_apply, Algebra.eval_rename]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem denote_closeFin (body : Expr (Fin 0)) :
    (Algebra.denote body.closeFin : Behavior) = Algebra.eval Fin.elim0 body := by
  rw [closeFin, Algebra.denote_close, Algebra.eval_rename]
  congr 1
  funext i
  exact Fin.elim0 i

/-- Compile a finite telescope using optimized bracket abstraction at each binder. -/
def bindAll : {n : Nat} → Expr (Fin n) → Term
  | 0, body => body.closeFin
  | _ + 1, body => bindAll body.bindFin

theorem bindAll_apply {n : Nat} (body : Expr (Fin n)) (env : Fin n → Behavior) :
    Observation.Behavior.applyList (Algebra.denote body.bindAll) (List.ofFn env).reverse =
      Algebra.eval env body := by
  open Observation.Behavior in
  induction n with
  | zero =>
    have he : env = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst env
    exact denote_closeFin body
  | succ n ih =>
    rw [List.ofFn_succ, List.reverse_cons, applyList_append]
    change Observation.Behavior.app (applyList (Algebra.denote body.bindFin.bindAll)
      (List.ofFn (fun i => env i.succ)).reverse) (env 0) = _
    rw [ih, eval_bindFin_apply]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem eval_treeCase_leaf {n : Nat} (test zero : Expr (Fin n)) (node : Expr (Fin (n + 2)))
    (env : Fin n → Behavior) (ht : Algebra.eval env test = Observation.Behavior.quoteTree .leaf) :
    Algebra.eval env (treeCase test zero node) = Algebra.eval env zero := by
  change Observation.Behavior.app (Observation.Behavior.app _ _) _ = _
  rw [ht, Observation.Behavior.quotedLeaf_apply]

theorem eval_treeCase_node {n : Nat} (test zero : Expr (Fin n)) (node : Expr (Fin (n + 2)))
    (env : Fin n → Behavior) (a b : QuotedTree)
    (ht : Algebra.eval env test = Observation.Behavior.quoteTree (.node a b)) :
    Algebra.eval env (treeCase test zero node) =
      Algebra.eval (Fin.cases (Observation.Behavior.quoteTree b) (Fin.cases (Observation.Behavior.quoteTree a) env)) node := by
  change Observation.Behavior.app (Observation.Behavior.app _ _) _ = _
  rw [ht, Observation.Behavior.quoteTree_node_apply, eval_bindFin_apply, eval_bindFin_apply]

theorem eval_treeLeft_node {n : Nat} (test : Expr (Fin n)) (env : Fin n → Behavior) (a b : QuotedTree)
    (ht : Algebra.eval env test = Observation.Behavior.quoteTree (.node a b)) :
    Algebra.eval env test.treeLeft = Observation.Behavior.quoteTree a := eval_treeCase_node _ _ _ _ a b ht

theorem eval_treeRight_node {n : Nat} (test : Expr (Fin n)) (env : Fin n → Behavior) (a b : QuotedTree)
    (ht : Algebra.eval env test = Observation.Behavior.quoteTree (.node a b)) :
    Algebra.eval env test.treeRight = Observation.Behavior.quoteTree b := eval_treeCase_node _ _ _ _ a b ht

theorem eval_natCases_nat {n : Nat} (test : Expr (Fin n)) (cases : List (Expr (Fin n)))
    (fallback : Expr (Fin n)) (env : Fin n → Behavior) (k : Nat)
    (ht : Algebra.eval env test = Observation.Behavior.quoteTree (TreeCode.nat k)) :
    Algebra.eval env (natCases test cases fallback) = Algebra.eval env (cases[k]?.getD fallback) := by
  cases cases with
  | nil => rw [natCases]; rfl
  | cons zero rest =>
    cases k with
    | zero =>
      rw [natCases]
      exact eval_treeCase_leaf _ _ _ _ ht
    | succ k =>
      rw [natCases]
      rw [eval_treeCase_node _ _ _ _ .leaf (TreeCode.nat k) ht]
      rw [eval_natCases_nat _ _ _ _ k rfl]
      simp only [List.getElem?_cons_succ, List.getElem?_map]
      cases rest[k]? <;> simp [Algebra.eval_rename]
termination_by cases.length

end Hstar.Expr
