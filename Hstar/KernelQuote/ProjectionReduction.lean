module

public import Hstar.KernelQuote.Selectors

/-! # Reduction certificates for the literal selectors -/

@[expose] public section
namespace Hstar.KernelQuote

open Development
local infixl:70 " ▹ " => Term.app

namespace Table
variable {n : Nat}

theorem substitute_rename {α β : Type} (f : α → β) (env : β → Term) (t : Expr α) :
    Expr.eval env (t.rename f) = Expr.eval (env ∘ f) t := by
  induction t <;> simp [Expr.eval,Expr.rename, *]

theorem abstract_reduce (b : Expr (Fin n)) (env : Fin n → Term) :
    Reduces (spine b.abstractAll (List.ofFn env).reverse) (Expr.eval env b) := by
  induction n with
  | zero =>
    rw [Expr.abstractAll,List.ofFn_zero,List.reverse_nil,Expr.close,substitute_rename]
    have e : Empty.elim ∘ (Fin.elim0 : Fin 0 → Empty) = env := by
      funext i
      exact Fin.elim0 i
    rw [e]
    exact .refl
  | succ n ih =>
    let t := b.rename (Fin.cases none some)
    rw [List.ofFn_succ,List.reverse_cons,spine,List.foldl_append]
    have a := ih t.abstract (fun i => env i.succ)
    refine (a.app_left (env 0)).trans ?_
    have d := Expr.abstract_apply t (fun i => env i.succ) (env 0)
    unfold t at d
    rw [substitute_rename] at d
    have k : Expr.extend (fun i => env i.succ) (env 0) ∘ Fin.cases none some = env := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rwa [k] at d

theorem projection_reduce (i : Fin n) (xs : Fin n → Term) :
    Reduces (spine (projection i) (List.ofFn xs)) (xs i) := by
  by_cases k : n = 1
  · subst n
    have e : i = 0 := Fin.ext (by omega)
    subst i
    rw [projection,ite_eq_left rfl,List.ofFn_succ,List.ofFn_zero]
    exact identity_apply _
  by_cases h : n = 2
  · subst n
    rw [projection,ite_eq_right k,ite_eq_left rfl,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
    by_cases h : i.val = 0
    · have e : i = 0 := Fin.ext h
      subst i
      rw [ite_eq_left h]
      exact .single (.k _ _)
    have e : i = 1 := Fin.ext (by simp; omega)
    subst i
    rw [ite_eq_right h]
    exact .head (.app_left (.k _ _) _) (identity_apply _)
  rw [projection,ite_eq_right k,ite_eq_right h]
  have e : (List.ofFn fun j : Fin n => xs j.rev).reverse = List.ofFn xs := by
    apply List.ext_getElem
    · simp
    intro j _ hj
    rw [List.length_ofFn] at hj
    simp only [List.getElem_reverse,List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp [Fin.val_rev]
    omega
  have d := abstract_reduce (.var i.rev) (fun j => xs j.rev)
  simpa [e,Expr.eval] using d

end Table

end Hstar.KernelQuote
