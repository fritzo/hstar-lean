module

public import Hstar.HeadReplay
public import Hstar.Constants
import Mathlib.Data.List.OfFn

/-!
# Finite readback of symbolic head forms

Abstract the symbolic argument variables and compile a head result back to
closed SKJ. This retains arbitrary residual arguments; it does not assert
that those arguments are normal or prove full Böhm approximation.
-/

@[expose] public section

namespace Hstar

namespace Observation.Behavior

theorem applyList_append (f : Behavior) (xs ys : List Behavior) :
    applyList f (xs ++ ys) = applyList (applyList f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (app f x)

theorem le_of_applyList_fin (n : Nat) (f g : Behavior)
    (h : ∀ env : Fin n → Behavior,
      applyList f (List.ofFn env).reverse ≤ applyList g (List.ofFn env).reverse) : f ≤ g := by
  induction n generalizing f g with
  | zero => exact h Fin.elim0
  | succ n ih =>
    apply Algebra.le_of_app_le
    intro x
    change app f x ≤ app g x
    apply ih
    intro env
    have hs : (List.ofFn (Fin.snoc env x)).reverse = x :: (List.ofFn env).reverse := by
      rw [List.ofFn_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [List.concat_eq_append]
      exact List.reverse_concat
    simpa only [hs, applyList] using h (Fin.snoc env x)

theorem ofCode_applyArgs (t : Code) (args : List Code) :
    ofCode (t.applyArgs args) = applyList (ofCode t) (args.map ofCode) := by
  induction args generalizing t with
  | nil => rfl
  | cons x xs ih => exact ih (.app t x)

theorem converges_iff_ne_bot (t : Code) : Converges t ↔ ofCode t ≠ ⊥ := by
  constructor
  · intro ht he
    exact not_converges_bot ((equiv_of_eq he).1 .hole ht)
  · intro ht
    by_contra hn
    exact ht (sound ((equiv_bot_iff t).mpr hn))

end Observation.Behavior

namespace Expr

/-- Close all scoped de Bruijn variables, with index zero bound innermost. -/
def abstractAll : {n : Nat} → Expr (Fin n) → Term
  | 0, body => (body.rename Fin.elim0).close
  | _n + 1, body => abstractAll ((body.rename (Fin.cases none some)).abstract)

open Observation (Behavior)

theorem abstractAll_apply {n : Nat} (body : Expr (Fin n)) (env : Fin n → Behavior) :
    Observation.Behavior.applyList (Algebra.denote body.abstractAll) (List.ofFn env).reverse =
      Algebra.eval env body := by
  induction n with
  | zero =>
    simp only [abstractAll, Algebra.denote_close, Algebra.eval_rename, List.ofFn_zero,
      List.reverse_nil, Observation.Behavior.applyList]
    congr 1
    funext v
    exact Fin.elim0 v
  | succ n ih =>
    rw [List.ofFn_succ, List.reverse_cons, Observation.Behavior.applyList_append]
    change Observation.Behavior.app
      (Observation.Behavior.applyList
        (Algebra.denote ((body.rename (Fin.cases none some)).abstract.abstractAll))
        (List.ofFn (fun v => env v.succ)).reverse) (env 0) = _
    rw [ih]
    change Algebra.app (Algebra.eval (fun v => env v.succ)
      (body.rename (Fin.cases none some)).abstract) (env 0) = _
    rw [Algebra.abstract_apply, Algebra.eval_rename]
    congr 1
    funext v
    refine Fin.cases ?_ (fun i => ?_) v
    · rfl
    · rfl

theorem abstractAll_le {n : Nat} (body : Expr (Fin n)) (f : Behavior)
    (h : ∀ env : Fin n → Behavior,
      Algebra.eval env body ≤ Observation.Behavior.applyList f (List.ofFn env).reverse) :
    Algebra.denote body.abstractAll ≤ f := by
  apply Observation.Behavior.le_of_applyList_fin n
  intro env
  rw [abstractAll_apply]
  exact h env

theorem eval_foldl_app {α : Type} (env : α → Behavior) (f : Expr α) (args : List (Expr α)) :
    Algebra.eval env (args.foldl Expr.app f) =
      Observation.Behavior.applyList (Algebra.eval env f) (args.map (Algebra.eval env)) := by
  induction args generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

end Expr

namespace Observation

def HeadExpr.toExpr {α : Type} : HeadExpr α → Expr α
  | .var v => .var v
  | .const t => .const t.erase
  | .app f x => .app f.toExpr x.toExpr

theorem HeadExpr.eval_toExpr {α : Type} (env : α → Behavior) (t : HeadExpr α) :
    Algebra.eval env t.toExpr = t.eval env := by
  induction t with
  | var => rfl
  | const t => exact (Behavior.denote_eq t.erase).trans (Behavior.sound t.erase_equiv)
  | app f x ihf ihx => exact congrArg₂ Behavior.app ihf ihx

theorem HeadExpr.eval_instantiate {α : Type} (env : α → Code) (t : HeadExpr α) :
    t.eval (fun v => Behavior.ofCode (env v)) = Behavior.ofCode (t.instantiate env) := by
  induction t with
  | var => rfl
  | const => rfl
  | app f x ihf ihx => exact congrArg₂ Behavior.app ihf ihx

def HeadResult.toExpr {α : Type} : HeadResult α → Expr α
  | .top => .const .top
  | .var v args => (args.map HeadExpr.toExpr).foldl Expr.app (.var v)

theorem HeadResult.eval_toExpr {α : Type} (env : α → Behavior) (result : HeadResult α) :
    Algebra.eval env result.toExpr = result.eval env := by
  cases result with
  | top => exact Behavior.denote_top
  | var v args =>
    rw [HeadResult.toExpr, Expr.eval_foldl_app]
    change Behavior.applyList (env v) ((args.map HeadExpr.toExpr).map (Algebra.eval env)) = _
    simp only [List.map_map, Function.comp_def, HeadExpr.eval_toExpr]
    rfl

theorem HeadResult.eval_instantiate {α : Type} (env : α → Code) (result : HeadResult α) :
    result.eval (fun v => Behavior.ofCode (env v)) =
      Behavior.ofCode ((result.head env).applyArgs (result.stack env)) := by
  cases result with
  | top => rfl
  | var v args =>
    rw [Behavior.ofCode_applyArgs]
    change Behavior.applyList (Behavior.ofCode (env v))
      (args.map (HeadExpr.eval (fun v => Behavior.ofCode (env v)))) =
        Behavior.applyList (Behavior.ofCode (env v))
          ((args.map (HeadExpr.instantiate env)).map Behavior.ofCode)
    simp only [List.map_map, Function.comp_def]
    apply congrArg (Behavior.applyList (Behavior.ofCode (env v)))
    apply List.map_congr_left
    intro x _hx
    exact HeadExpr.eval_instantiate env x

def HeadResult.compile {n : Nat} (result : HeadResult (Fin n)) : Term := result.toExpr.abstractAll

theorem HeadResult.compile_apply {n : Nat} (result : HeadResult (Fin n))
    (env : Fin n → Behavior) :
    Behavior.applyList (Algebra.denote result.compile) (List.ofFn env).reverse = result.eval env :=
  (Expr.abstractAll_apply result.toExpr env).trans (result.eval_toExpr env)

/-- Closing a symbolic head exposure produces an approximation of the source. -/
theorem HeadExposure.compile_le {n : Nat} {t : Code} {result : HeadResult (Fin n)}
    (h : HeadExposure (.const t) (List.ofFn (fun v : Fin n => HeadExpr.var v)).reverse result) :
    Algebra.denote result.compile ≤ (Behavior.ofCode t : Behavior) := by
  apply Expr.abstractAll_le
  intro env
  rw [result.eval_toExpr]
  have hs := h.sound env
  simpa only [HeadExpr.evalStack, HeadExpr.eval, List.map_reverse, List.map_ofFn,
    Function.comp_def] using hs

theorem HeadResult.compile_observes {n : Nat} (result : HeadResult (Fin n))
    (env : Fin n → Code) (h : Succeeds (result.head env) (result.stack env)) :
    Probe (.ofTerm result.compile) (List.ofFn env).reverse := by
  have he : Behavior.ofCode ((Code.ofTerm result.compile).applyArgs (List.ofFn env).reverse) =
      Behavior.ofCode ((result.head env).applyArgs (result.stack env)) := by
    rw [Behavior.ofCode_applyArgs, ← Behavior.denote_eq]
    simp only [List.map_reverse, List.map_ofFn]
    exact (result.compile_apply (fun v => Behavior.ofCode (env v))).trans (result.eval_instantiate env)
  have hc : Converges ((result.head env).applyArgs (result.stack env)) := by
    apply (converges_applyArgs _ _).mpr
    exact ⟨0, by simpa only [List.replicate_zero, List.append_nil] using h⟩
  apply (converges_applyArgs _ _).mp
  apply (Behavior.converges_iff_ne_bot _).mpr
  rw [he]
  exact (Behavior.converges_iff_ne_bot _).mp hc

/-- Readback preserves the particular observation used to expose the head. -/
theorem head_readback_fin {n : Nat} (t : Code) (env : Fin n → Code)
    (h : Succeeds t (List.ofFn env).reverse) :
    ∃ result : HeadResult (Fin n), Algebra.denote result.compile ≤ (Behavior.ofCode t : Behavior) ∧
      Probe (.ofTerm result.compile) (List.ofFn env).reverse := by
  obtain ⟨fuel, hfuel⟩ := h.bounded
  have hs : Within fuel ((HeadExpr.const t).instantiate env)
      (((List.ofFn (fun v : Fin n => HeadExpr.var v)).reverse).map (HeadExpr.instantiate env)) := by
    simpa only [HeadExpr.instantiate, List.map_reverse, List.map_ofFn, Function.comp_def] using hfuel
  obtain ⟨result, _cost, hr, hw, _hle, _progress⟩ := HeadExposure.replay env fuel _ _ hs
  exact ⟨result, hr.compile_le, result.compile_observes env hw.succeeds⟩

theorem head_readback_succeeds (t : Code) (args : List Code) (h : Succeeds t args) :
    ∃ (n : Nat) (result : HeadResult (Fin n)),
      Algebra.denote result.compile ≤ (Behavior.ofCode t : Behavior) ∧
        Probe (.ofTerm result.compile) args := by
  have hs : Succeeds t (List.ofFn args.reverse.get).reverse := by
    simpa only [List.ofFn_get, List.reverse_reverse] using h
  obtain ⟨result, hr, hobs⟩ := head_readback_fin t args.reverse.get hs
  exact ⟨args.reverse.length, result, hr,
    by simpa only [List.ofFn_get, List.reverse_reverse] using hobs⟩

/-- A finite head form below t preserves any specified solvability probe. -/
theorem head_readback_probe (t : Code) (args : List Code) (h : Probe t args) :
    ∃ (n : Nat) (result : HeadResult (Fin n)),
      Algebra.denote result.compile ≤ (Behavior.ofCode t : Behavior) ∧
        Probe (.ofTerm result.compile) args := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨n, result, hr, m, hm⟩ := head_readback_succeeds t _ hk
  refine ⟨n, result, hr, k + m, ?_⟩
  simpa only [List.append_assoc, List.replicate_append_replicate] using hm

end Observation
end Hstar
