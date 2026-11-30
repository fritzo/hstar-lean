module

public import Hstar.GenericABind.Projection
public import Hstar.GenericABind.Relabel

/-! Moving a concrete projection along an injective relabeling of its
live names, and leaving terms untouched when rounding fresh names. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (HeadExpr)

theorem CodeProjection.relabel {ps : List PairChoice} {env env' : CodeAssignment}
    {n : Nat} {t : Expr n} {p : HeadExpr (Fin n)} (h : CodeProjection ps env t p)
    (ρ : Nat → Nat) (agree : ∀ a, env' (a.relabel ρ) = env a) :
    CodeProjection ps env' (t.relabel ρ) p := by
  induction h with
  | var i => exact .var i
  | code c => exact .code c
  | atom a =>
    change CodeProjection ps env' (.atom (a.relabel ρ)) (.const (env a))
    rw [← agree]
    exact .atom _
  | constructorCode n =>
    rw [Expr.relabel_rename]
    exact .constructorCode n
  | app _ _ hf hx => exact .app hf hx
  | join _ _ hf hx => exact .join hf hx
  | lam _ ih => exact .lam ih
  | bind _ ih => exact .bind ih
  | frozen _ ih =>
    rw [Expr.relabel_rename]
    exact .frozen ih
  | primitive h => exact h.elim

end Hstar.GenericABind
