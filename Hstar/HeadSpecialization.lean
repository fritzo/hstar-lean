module

public import Hstar.NormalReadback

/-! Holding all but one symbolic variable fixed at supplied closed programs. -/

@[expose] public section

namespace Hstar.Observation.HeadExpr

def subst {α β : Type} (σ : α → HeadExpr β) : HeadExpr α → HeadExpr β
  | .var v => σ v
  | .const t => .const t
  | .app f x => .app (f.subst σ) (x.subst σ)

theorem instantiate_subst {α β : Type} (σ : α → HeadExpr β) (env : β → Code) (t : HeadExpr α) :
    (t.subst σ).instantiate env = t.instantiate (fun i => (σ i).instantiate env) := by
  induction t with
  | var => rfl
  | const => rfl
  | app f x hf hx => exact congrArg₂ Code.app hf hx

theorem eval_subst {α β : Type} (σ : α → HeadExpr β) (env : β → Behavior) (t : HeadExpr α) :
    (t.subst σ).eval env = t.eval (fun i => (σ i).eval env) := by
  induction t with
  | var => rfl
  | const => rfl
  | app f x hf hx => exact congrArg₂ Behavior.app hf hx

def specialize {α : Type} [DecidableEq α] (env : α → Code) (v : α) (t : HeadExpr α) : HeadExpr (Fin 1) :=
  t.subst (fun i => if i = v then .var 0 else .const (env i))

theorem instantiate_specialize {α : Type} [DecidableEq α] (env : α → Code) (v : α) (t : HeadExpr α) :
    (t.specialize env v).instantiate (fun _ => env v) = t.instantiate env := by
  rw [specialize, instantiate_subst]
  congr 1
  funext i
  by_cases hi : i = v
  · subst i; simp only [ite_true, instantiate]
  · simp only [hi, ite_false, instantiate]

theorem specialize_bound {α : Type} [DecidableEq α] (env : α → Code) (v : α) (t : HeadExpr α)
    (h : ∀ target : α → Behavior, t.eval target ≤ target v) :
    ∀ x : Behavior, (t.specialize env v).eval (fun _ => x) ≤ x := by
  intro x
  rw [specialize, eval_subst]
  have hh := h (fun i => if i = v then x else Behavior.ofCode (env i))
  simp only [ite_true] at hh
  convert hh using 1
  congr 2
  funext i
  by_cases hi : i = v <;> simp only [hi, ite_true, ite_false, eval]

theorem rename_var_inv {α β : Type} (t : HeadExpr α) (ρ : α → β) (v : β)
    (h : t.rename ρ = .var v) : ∃ i, t = .var i := by
  cases t with
  | var i => exact ⟨i, rfl⟩
  | const => cases h
  | app => cases h

end Hstar.Observation.HeadExpr
