module

public import Hstar.TreeProgram

/-! # Scope-safe builders for finite tree programs -/

@[expose] public section

namespace Hstar.TreeExpr

def liftRen {n m : Nat} (ρ : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 (fun v => (ρ v).succ)

def rename {n m : Nat} (ρ : Fin n → Fin m) : TreeExpr n → TreeExpr m
  | .var v => .var (ρ v)
  | .leaf => .leaf
  | .literal t => .literal t
  | .letE a b => .letE (rename ρ a) (rename (liftRen ρ) b)
  | .node a b => .node (rename ρ a) (rename ρ b)
  | .branch t z b => .branch (rename ρ t) (rename ρ z) (rename (liftRen (liftRen ρ)) b)
  | .recur t => .recur (rename ρ t)
  | .invoke body t => .invoke body (rename ρ t)

theorem Eval.rename {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {e : TreeExpr n} {value : QuotedTree} (h : Eval program env e value) :
    {m : Nat} → (ρ : Fin n → Fin m) → (env' : Fin m → QuotedTree) →
      (∀ i, env' (ρ i) = env i) → Eval program env' (e.rename ρ) value := by
  induction h with
  | var env v =>
    intro m ρ env' he
    change Eval _ env' (.var (ρ v)) (env v)
    rw [← he v]
    exact .var _ _
  | leaf env => intro m ρ env' _; exact .leaf env'
  | literal env t => intro m ρ env' _; exact .literal env' t
  | node ha hb ia ib =>
    intro m ρ env' he
    exact .node (ia ρ env' he) (ib ρ env' he)
  | letE ha hb ia ib =>
    intro m ρ env' he
    apply Eval.letE (ia ρ env' he)
    apply ib (liftRen ρ) _
    intro i
    exact Fin.cases rfl (fun j => he j) i
  | branchLeaf ht hz it iz =>
    intro m ρ env' he
    exact .branchLeaf (it ρ env' he) (iz ρ env' he)
  | branchNode ht hb it ib =>
    intro m ρ env' he
    apply Eval.branchNode (it ρ env' he)
    apply ib (liftRen (liftRen ρ)) _
    intro i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => he k) j) i
  | recur ht hb it _ =>
    intro m ρ env' he
    exact .recur (it ρ env' he) hb
  | invoke ht hb it _ =>
    intro m ρ env' he
    exact .invoke (it ρ env' he) hb

/-- Inspect the Boolean/tree tag while preserving the original environment
in both continuations. The true continuation ignores the tag's fields. -/
def choose {n : Nat} (test yes no : TreeExpr n) : TreeExpr n :=
  .branch test no (yes.rename (fun i => i.succ.succ))

theorem Eval.choose_false {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {test yes no : TreeExpr n} {value : QuotedTree} (ht : Eval program env test .leaf)
    (hn : Eval program env no value) : Eval program env (choose test yes no) value :=
  .branchLeaf ht hn

theorem Eval.choose_true {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {test yes no : TreeExpr n} {x y value : QuotedTree} (ht : Eval program env test (.node x y))
    (hy : Eval program env yes value) : Eval program env (choose test yes no) value :=
  .branchNode ht (hy.rename _ _ (fun _ => rfl))

def left {n : Nat} (t : TreeExpr n) : TreeExpr n := .branch t .leaf (.var 1)

def right {n : Nat} (t : TreeExpr n) : TreeExpr n := .branch t .leaf (.var 0)

def some {n : Nat} (t : TreeExpr n) : TreeExpr n := .node .leaf t

def bindOption {n : Nat} (t : TreeExpr n) (body : TreeExpr (n + 1)) : TreeExpr n :=
  .branch t .leaf (body.rename (Fin.cases 0 (fun i => i.succ.succ)))

theorem Eval.bindOption_none {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {t : TreeExpr n} {body : TreeExpr (n + 1)} (ht : Eval program env t .leaf) :
    Eval program env (bindOption t body) .leaf := .branchLeaf ht (.leaf _)

theorem Eval.bindOption_some {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {t : TreeExpr n} {body : TreeExpr (n + 1)} {mark x value : QuotedTree}
    (ht : Eval program env t (.node mark x))
    (hb : Eval program (Fin.cases x env) body value) : Eval program env (bindOption t body) value :=
  .branchNode ht (hb.rename _ _ (fun i => Fin.cases rfl (fun _ => rfl) i))

end Hstar.TreeExpr
