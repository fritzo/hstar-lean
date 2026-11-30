module

public import Hstar.Cut.Program

/-! Syntactic scope laws needed to extend adaptive normalization certificates by fresh neutral arguments. -/

@[expose] public section

namespace Hstar.CutProgram

open LambdaKappa (liftRen)

theorem rename_comp {n m k : Nat} (t : CutProgram n) (ρ : Fin n → Fin m) (τ : Fin m → Fin k) :
    (t.rename ρ).rename τ = t.rename (fun i => τ (ρ i)) :=
  match t with
  | .var _ | .bot | .top => rfl
  | .app f x => congrArg₂ CutProgram.app (rename_comp f ρ τ) (rename_comp x ρ τ)
  | .join f x => congrArg₂ CutProgram.join (rename_comp f ρ τ) (rename_comp x ρ τ)
  | .kon b => congrArg CutProgram.kon (rename_comp b ρ τ)
  | .cut p b => congrArg (CutProgram.cut p) (rename_comp b ρ τ)
  | .lam b => by
    change CutProgram.lam ((b.rename (liftRen ρ)).rename (liftRen τ)) = _
    rw [rename_comp b]
    congr 2
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem rename_id {n : Nat} (t : CutProgram n) : t.rename id = t :=
  match t with
  | .var _ | .bot | .top => rfl
  | .app f x => congrArg₂ CutProgram.app (rename_id f) (rename_id x)
  | .join f x => congrArg₂ CutProgram.join (rename_id f) (rename_id x)
  | .kon b => congrArg CutProgram.kon (rename_id b)
  | .cut p b => congrArg (CutProgram.cut p) (rename_id b)
  | .lam b => by
    have he : liftRen (id : Fin n → Fin n) = id := funext (fun i => Fin.cases rfl (fun _ => rfl) i)
    change CutProgram.lam (b.rename (liftRen id)) = _
    rw [he, rename_id b]

theorem subst_rename {n m k : Nat} (t : CutProgram n)
    (ρ : Fin n → Fin m) (σ : Fin m → CutProgram k) :
    (t.rename ρ).subst σ = t.subst (fun i => σ (ρ i)) :=
  match t with
  | .var _ | .bot | .top => rfl
  | .app f x => congrArg₂ CutProgram.app (subst_rename f ρ σ) (subst_rename x ρ σ)
  | .join f x => congrArg₂ CutProgram.join (subst_rename f ρ σ) (subst_rename x ρ σ)
  | .kon b => congrArg CutProgram.kon (subst_rename b ρ σ)
  | .cut p b => congrArg (CutProgram.cut p) (subst_rename b ρ σ)
  | .lam b => by
    change CutProgram.lam ((b.rename (liftRen ρ)).subst (liftSub σ)) = _
    rw [subst_rename b]
    congr 2
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem rename_subst {n m k : Nat} (t : CutProgram n)
    (σ : Fin n → CutProgram m) (ρ : Fin m → Fin k) :
    (t.subst σ).rename ρ = t.subst (fun i => (σ i).rename ρ) :=
  match t with
  | .var _ | .bot | .top => rfl
  | .app f x => congrArg₂ CutProgram.app (rename_subst f σ ρ) (rename_subst x σ ρ)
  | .join f x => congrArg₂ CutProgram.join (rename_subst f σ ρ) (rename_subst x σ ρ)
  | .kon b => congrArg CutProgram.kon (rename_subst b σ ρ)
  | .cut p b => congrArg (CutProgram.cut p) (rename_subst b σ ρ)
  | .lam b => by
    change CutProgram.lam ((b.subst (liftSub σ)).rename (liftRen ρ)) = _
    rw [rename_subst b]
    congr 2
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    change ((σ j).rename Fin.succ).rename (liftRen ρ) = ((σ j).rename ρ).rename Fin.succ
    rw [rename_comp, rename_comp]
    rfl

theorem subst_vars {n m : Nat} (t : CutProgram n) (ρ : Fin n → Fin m) :
    t.subst (fun i => .var (ρ i)) = t.rename ρ :=
  match t with
  | .var _ | .bot | .top => rfl
  | .app f x => congrArg₂ CutProgram.app (subst_vars f ρ) (subst_vars x ρ)
  | .join f x => congrArg₂ CutProgram.join (subst_vars f ρ) (subst_vars x ρ)
  | .kon b => congrArg CutProgram.kon (subst_vars b ρ)
  | .cut p b => congrArg (CutProgram.cut p) (subst_vars b ρ)
  | .lam b => by
    have he : liftSub (fun i => CutProgram.var (ρ i)) =
        (fun i => CutProgram.var (liftRen ρ i)) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    change CutProgram.lam (b.subst _) = _
    rw [he, subst_vars b]
    rfl

theorem weaken_subst {n m : Nat} (t : CutProgram n) (σ : Fin n → CutProgram m) :
    (t.rename Fin.succ).subst (liftSub σ) = (t.subst σ).rename Fin.succ := by
  rw [subst_rename, rename_subst]
  rfl

theorem substZero_weaken {n : Nat} (t : CutProgram n) (x : CutProgram n) :
    (t.rename Fin.succ).substZero x = t := by
  rw [substZero, subst_rename]
  change t.subst (fun i => .var i) = t
  exact (subst_vars t id).trans (rename_id t)

theorem substZero_var {n : Nat} (body : CutProgram (n + 1)) (v : Fin n) :
    body.substZero (.var v) = body.rename (Fin.cases v id) := by
  rw [substZero]
  have he : Fin.cases (CutProgram.var v) CutProgram.var =
      (fun i : Fin (n + 1) => CutProgram.var (Fin.cases v id i)) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [he, subst_vars]

theorem rename_substZero {n m : Nat} (body : CutProgram (n + 1)) (x : CutProgram n)
    (ρ : Fin n → Fin m) :
    (body.substZero x).rename ρ = (body.rename (liftRen ρ)).substZero (x.rename ρ) := by
  rw [substZero, rename_subst, substZero, subst_rename]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem rename_apps {n m : Nat} (f : CutProgram n) (xs : List (CutProgram n))
    (ρ : Fin n → Fin m) : (f.apps xs).rename ρ =
      (f.rename ρ).apps (xs.map (CutProgram.rename ρ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

theorem isZero_rename {n m : Nat} (t : CutProgram n) (ρ : Fin n → Fin m) :
    (t.rename ρ).isZero = t.isZero := by
  cases t with
  | var | bot | top | app | join | lam | kon => rfl
  | cut p _ => cases p <;> rfl

theorem subst_subst {n m k : Nat} (t : CutProgram n)
    (σ : Fin n → CutProgram m) (τ : Fin m → CutProgram k) :
    (t.subst σ).subst τ = t.subst (fun i => (σ i).subst τ) :=
  match t with
  | .var _ | .bot | .top => rfl
  | .app f x => congrArg₂ CutProgram.app (subst_subst f σ τ) (subst_subst x σ τ)
  | .join f x => congrArg₂ CutProgram.join (subst_subst f σ τ) (subst_subst x σ τ)
  | .kon b => congrArg CutProgram.kon (subst_subst b σ τ)
  | .cut p b => congrArg (CutProgram.cut p) (subst_subst b σ τ)
  | .lam b => by
    change CutProgram.lam ((b.subst (liftSub σ)).subst (liftSub τ)) = _
    rw [subst_subst b]
    congr 2
    funext i
    exact Fin.cases rfl (fun j => weaken_subst (σ j) τ) i

theorem subst_substZero {n m : Nat} (body : CutProgram (n + 1)) (x : CutProgram n)
    (σ : Fin n → CutProgram m) : (body.substZero x).subst σ =
      (body.subst (liftSub σ)).substZero (x.subst σ) := by
  rw [substZero, subst_subst, substZero, subst_subst]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => (substZero_weaken (σ j) (x.subst σ)).symm) i

theorem subst_apps {n m : Nat} (f : CutProgram n) (xs : List (CutProgram n))
    (σ : Fin n → CutProgram m) : (f.apps xs).subst σ =
      (f.subst σ).apps (xs.map (CutProgram.subst σ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

theorem isZero_subst {n m : Nat} (t : CutProgram n) (σ : Fin n → CutProgram m) :
    t.isZero = true → (t.subst σ).isZero = true := by
  cases t with
  | var | top | app | join | lam | kon => intro h; cases h
  | bot => intro _; rfl
  | cut p _ => cases p <;> intro h <;> first | rfl | cases h

end Hstar.CutProgram
