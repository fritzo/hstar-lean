module

public import Hstar.RuntimeShapes
public import Hstar.RuntimeAdditivity

/-! Transfer the generic test through the existing finite source compiler.
Source programs may contain redexes and recursion; normalization is not a
premise. `skeleton` excludes source joins and TOP for exact failure. -/

@[expose] public section

namespace Hstar.LambdaKappa

open Observation

def toHeadExpr {n : Nat} (t : LambdaKappa n) : HeadExpr (Fin n) := t.toExpr.toHeadExpr

theorem eval_toHeadExpr {n : Nat} (t : LambdaKappa n) (env : Fin n → Behavior) :
    t.toHeadExpr.eval env = t.denote env := t.toExpr.eval_toHeadExpr env

theorem toHeadExpr_joinFree {n : Nat} (t : LambdaKappa n) (ht : t.skeleton = true) :
    t.toHeadExpr.joinFree = true := by
  rw [toHeadExpr, Expr.joinFree_toHeadExpr]
  induction t with
  | var => rfl
  | bot => rfl
  | top | join => cases ht
  | app f x hf hx =>
    obtain ⟨hfa, hxa⟩ := Bool.and_eq_true_iff.mp ht
    exact Bool.and_eq_true_iff.mpr ⟨hf hfa, hx hxa⟩
  | lam b ih =>
    change (b.toExpr.rename unbind).abstract.joinFree = true
    rw [Expr.joinFree_abstract, Expr.joinFree_rename]
    exact ih ht
  | kon b ih =>
    change true && b.toExpr.joinFree = true
    exact ih ht

theorem shape_test_pass {count : Nat} (c : LambdaKappa count)
    (shapes : Fin count → HeadShape) {n : Nat}
    {result : HeadResult (RuntimeShapes.Payloads shapes ⊕ Fin n)}
    (h : HeadTest (RuntimeShapes.program c.toHeadExpr shapes) n result)
    (hp : result.testPasses = true) (w : Fin count → Behavior)
    (hw : ∀ k, (shapes k).Within (w k)) : c.denote w ≠ ⊥ := by
  rw [← c.eval_toHeadExpr]
  exact RuntimeShapes.pass_sound c.toHeadExpr shapes h hp w hw

theorem shape_test_fail {count : Nat} (c : LambdaKappa count)
    (shapes : Fin count → HeadShape) (hc : c.skeleton = true) {n : Nat}
    {payload : RuntimeShapes.Payloads shapes}
    {args : List (HeadExpr (RuntimeShapes.Payloads shapes ⊕ Fin n))}
    (h : HeadTest (RuntimeShapes.program c.toHeadExpr shapes) n (.var (.inl payload) args)) :
    c.denote (fun k => Algebra.denote (shapes k).bottomWitness) = ⊥ := by
  rw [← c.eval_toHeadExpr]
  exact (RuntimeShapes.fail_counterexample c.toHeadExpr shapes h (c.toHeadExpr_joinFree hc)).1

theorem shape_no_head_diverges {count : Nat} (c : LambdaKappa count)
    (shapes : Fin count → HeadShape)
    (hn : ¬ (RuntimeShapes.program c.toHeadExpr shapes).HasHead)
    (w : Fin count → Behavior) (hw : ∀ k, (shapes k).Within (w k)) : c.denote w = ⊥ := by
  rw [← c.eval_toHeadExpr]
  exact RuntimeShapes.no_head_diverges c.toHeadExpr shapes hn w hw

end Hstar.LambdaKappa
