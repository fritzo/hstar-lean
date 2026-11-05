module

public import Hstar.Algebra
import Batteries.Logic
import Mathlib.Tactic.Finiteness.Attr

/-! # Free-variable-aware bracket abstraction

K retains closed subexpressions once. B and C handle applications in which
only one side depends on the abstracted variable. All combinators are the
existing derived finite SKJ terms. Correctness holds in every combinatory
algebra, without extensionality or observational assumptions.
-/

@[expose] public section

namespace Hstar.Expr

/-- Remove the newest variable if it does not occur. -/
def lower {α : Type} : Expr (Option α) → Option (Expr α)
  | .var none => none
  | .var (some a) => some (.var a)
  | .const t => some (.const t)
  | .app f x => do return .app (← lower f) (← lower x)

def abstractOptimized {α : Type} : Expr (Option α) → Expr α
  | .var none => .const .identity
  | .var (some a) => .app (.const .k) (.var a)
  | .const t => .app (.const .k) (.const t)
  | .app f x => match lower f, lower x with
    | some f, some x => .app (.const .k) (.app f x)
    | some f, none => .app (.app (.const .b) f) (abstractOptimized x)
    | none, some x => .app (.app (.const .c) (abstractOptimized f)) x
    | none, none => .app (.app (.const .s) (abstractOptimized f)) (abstractOptimized x)

end Hstar.Expr

namespace Hstar.Algebra

variable {D : Type*} [CombinatoryAlgebra D]

open scoped Algebra

theorem lower_correct {α : Type} (body : Expr (Option α)) (env : α → D) (x : D)
    {result : Expr α} (h : body.lower = some result) :
    eval env result = eval (extend env x) body := by
  induction body generalizing result with
  | var a =>
    cases a with
    | none => simp [Expr.lower] at h
    | some a =>
      simp only [Expr.lower, Option.some.injEq] at h
      subst result
      rfl
  | const t =>
    simp only [Expr.lower, Option.some.injEq] at h
    subst result
    rfl
  | app f g ihf ihg =>
    cases hf : f.lower with
    | none => simp [Expr.lower, hf] at h
    | some f' =>
      cases hg : g.lower with
      | none => simp [Expr.lower, hf, hg] at h
      | some g' =>
        simp only [Expr.lower, hf, hg, Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq] at h
        subst result
        exact congrArg₂ app (ihf hf) (ihg hg)

theorem abstractOptimized_apply {α : Type} (body : Expr (Option α)) (env : α → D) (x : D) :
    eval env body.abstractOptimized ⬝ x = eval (extend env x) body := by
  induction body with
  | var a =>
    cases a with
    | none => exact identity_apply x
    | some a => exact k_apply (env a) x
  | const t => exact k_apply (denote t) x
  | app f g ihf ihg =>
    cases hf : f.lower with
    | none =>
      cases hg : g.lower with
      | none =>
        simp only [Expr.abstractOptimized, hf, hg, eval, s_apply, ihf, ihg]
      | some g' =>
        simp only [Expr.abstractOptimized, hf, hg, eval, c_apply, ihf, lower_correct g env x hg]
    | some f' =>
      cases hg : g.lower with
      | none =>
        simp only [Expr.abstractOptimized, hf, hg, eval, b_apply, ihg, lower_correct f env x hf]
      | some g' =>
        simp only [Expr.abstractOptimized, hf, hg, eval, k_apply,
          lower_correct f env x hf, lower_correct g env x hg]

end Hstar.Algebra
