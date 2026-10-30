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

/-- The selected branch can be verified without executions of unused branches. -/
def dispatchLookup {n : Nat} (key : QuotedTree) (cases : List (QuotedTree × TreeExpr n)) : Option (TreeExpr n) :=
  cases.foldr (fun c rest => if key == c.1 then Option.some c.2 else rest) none

theorem Eval.dispatch_lookup {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {key selected fallback : TreeExpr n} {k value : QuotedTree}
    {cases : List (QuotedTree × TreeExpr n)} (hk : Eval program env key k)
    (hl : dispatchLookup k cases = Option.some selected) (hs : Eval program env selected value) :
    Eval program env (TreeExpr.dispatch key cases fallback) value := by
  induction cases with
  | nil => simp only [dispatchLookup, List.foldr_nil] at hl; contradiction
  | cons c cs ih =>
    have ht := Eval.equal hk (Eval.literal _ c.1)
    cases hb : k == c.1 with
    | false =>
      simp only [dispatchLookup, List.foldr_cons, hb, Bool.false_eq_true, ↓reduceIte] at hl
      have ht' : Eval program env (TreeExpr.equal key (.literal c.1)) .leaf := by
        simpa only [hb, TreeFunction.boolean] using ht
      exact .choose_false ht' (ih hl)
    | true =>
      simp only [dispatchLookup, List.foldr_cons, hb, ↓reduceIte, Option.some.injEq] at hl
      subst selected
      have ht' : Eval program env (TreeExpr.equal key (.literal c.1)) (.node .leaf .leaf) := by
        simpa only [hb, TreeFunction.boolean] using ht
      exact .choose_true ht' hs

theorem Eval.dispatch_none {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {key fallback : TreeExpr n} {k value : QuotedTree}
    {cases : List (QuotedTree × TreeExpr n)} (hk : Eval program env key k)
    (hl : dispatchLookup k cases = none) (hf : Eval program env fallback value) :
    Eval program env (TreeExpr.dispatch key cases fallback) value := by
  induction cases with
  | nil => exact hf
  | cons c cs ih =>
    have ht := Eval.equal hk (Eval.literal _ c.1)
    cases hb : k == c.1 with
    | false =>
      simp only [dispatchLookup, List.foldr_cons, hb, Bool.false_eq_true, ↓reduceIte] at hl
      have ht' : Eval program env (TreeExpr.equal key (.literal c.1)) .leaf := by
        simpa only [hb, TreeFunction.boolean] using ht
      exact .choose_false ht' (ih hl)
    | true => simp only [dispatchLookup, List.foldr_cons, hb, ↓reduceIte, reduceCtorEq] at hl

end Hstar.TreeExpr
