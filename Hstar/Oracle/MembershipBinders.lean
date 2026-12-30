module

public import Hstar.Oracle.MembershipSyntax

/-! # Preserve the graph parameter through binding and specialization
-/

@[expose] public section
namespace Hstar.Membership
open Power (Ren upRen)
open Power.Base (num)
open Power.Source (Object Subst)
variable {n m : Nat}

theorem Formula.render_rename (p : Formula n) (r : Fin n → Fin m) (σ : Ren (ctx n) (ctx m))
    (h : ∀ i, σ (slot i) = slot (r i)) (e : σ (edges n) = edges m) :
    (p.rename r).render = p.render.rename σ := by
  have next {n m : Nat} {r : Fin n → Fin m} {σ : Ren (ctx n) (ctx m)}
      (h : ∀ i, σ (slot i) = slot (r i)) :
      ∀ i : Fin (n + 1), upRen num σ (slot i) = slot (lift r i) := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg Power.Var.there (h j)
  induction p generalizing m with
  | eq | mem => simp only [rename,render,key,Power.Source.Formula.rename,Object.rename,h,e]
  | neg _ ih => exact congrArg Power.Source.Formula.neg (ih r σ h e)
  | and _ _ ih jh => exact congr (congrArg Power.Source.Formula.and (ih r σ h e)) (jh r σ h e)
  | or _ _ ih jh => exact congr (congrArg Power.Source.Formula.or (ih r σ h e)) (jh r σ h e)
  | iff _ _ ih jh => exact congr (congrArg Power.Source.Formula.iff (ih r σ h e)) (jh r σ h e)
  | imp _ _ ih jh => exact congr (congrArg Power.Source.Formula.imp (ih r σ h e)) (jh r σ h e)
  | all _ ih =>
    exact congrArg (Power.Source.Formula.all num)
      (ih (lift r) (upRen num σ) (next h) (congrArg Power.Var.there e))
  | ex _ ih =>
    exact congrArg (Power.Source.Formula.ex num)
      (ih (lift r) (upRen num σ) (next h) (congrArg Power.Var.there e))

theorem Formula.render_shift (p : Formula n) : p.shift.render = p.render.shift num :=
  p.render_rename Fin.succ (fun i => .there i) (fun _ => rfl) rfl

theorem Formula.render_subst (p : Formula n) (r : Fin n → Fin m) (σ : Subst (ctx n) (ctx m))
    (h : ∀ i, σ (slot i) = .var (slot (r i))) (e : σ (edges n) = .var (edges m)) :
    (p.rename r).render = p.render.substitute σ := by
  have next {n m : Nat} {r : Fin n → Fin m} {σ : Subst (ctx n) (ctx m)}
      (h : ∀ i, σ (slot i) = .var (slot (r i))) :
      ∀ i : Fin (n + 1), Subst.lift num σ (slot i) = .var (slot (lift r i)) := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg (Object.rename (fun i => .there i)) (h j)
  induction p generalizing m with
  | eq | mem => simp only [rename,render,key,Power.Source.Formula.substitute,Object.substitute,h,e]
  | neg _ ih => exact congrArg Power.Source.Formula.neg (ih r σ h e)
  | and _ _ ih jh => exact congr (congrArg Power.Source.Formula.and (ih r σ h e)) (jh r σ h e)
  | or _ _ ih jh => exact congr (congrArg Power.Source.Formula.or (ih r σ h e)) (jh r σ h e)
  | iff _ _ ih jh => exact congr (congrArg Power.Source.Formula.iff (ih r σ h e)) (jh r σ h e)
  | imp _ _ ih jh => exact congr (congrArg Power.Source.Formula.imp (ih r σ h e)) (jh r σ h e)
  | all _ ih =>
    exact congrArg (Power.Source.Formula.all num)
      (ih (lift r) (Subst.lift num σ) (next h) (congrArg (Object.rename (fun i => .there i)) e))
  | ex _ ih =>
    exact congrArg (Power.Source.Formula.ex num)
      (ih (lift r) (Subst.lift num σ) (next h) (congrArg (Object.rename (fun i => .there i)) e))

theorem Formula.render_fill (p : Formula (n + 1)) (i : Fin n) :
    (p.fill i).render = p.render.fill (.var (slot i)) := by
  apply p.render_subst (Fin.cases i id) (Subst.first (.var (slot i))) _ rfl
  intro j
  cases j using Fin.cases <;> rfl

end Hstar.Membership
