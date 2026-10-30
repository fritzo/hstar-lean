module

public import Hstar.TreeFunctions

/-! # Finite constructor dispatch compiled to tree programs -/

@[expose] public section

namespace Hstar.TreeExpr

def dispatch {n : Nat} (key : TreeExpr n) (cases : List (QuotedTree × TreeExpr n))
    (fallback : TreeExpr n := .leaf) : TreeExpr n :=
  cases.foldr (fun c rest => choose (equal key (.literal c.1)) c.2 rest) fallback

def dispatchValue (key : QuotedTree) (cases : List (QuotedTree × QuotedTree))
    (fallback : QuotedTree := .leaf) : QuotedTree :=
  cases.foldr (fun c rest => if key == c.1 then c.2 else rest) fallback

theorem Eval.dispatch {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {key : TreeExpr n} {k : QuotedTree} {cases : List (QuotedTree × TreeExpr n)}
    {values : List (QuotedTree × QuotedTree)} {fallback : TreeExpr n} {v : QuotedTree}
    (hk : Eval program env key k)
    (hc : List.Forall₂ (fun c r => c.1 = r.1 ∧ Eval program env c.2 r.2) cases values)
    (hf : Eval program env fallback v) :
    Eval program env (dispatch key cases fallback) (dispatchValue k values v) := by
  induction hc with
  | nil => exact hf
  | @cons c r cs rs h hs ih =>
    rcases h with ⟨he, hc⟩
    rcases c with ⟨ck, ce⟩
    rcases r with ⟨rk, rv⟩
    dsimp only at he hc
    subst rk
    simpa only [TreeExpr.dispatch, dispatchValue, List.foldr_cons] using
      Eval.choose_bool (Eval.equal hk (Eval.literal _ ck)) hc ih

end Hstar.TreeExpr
