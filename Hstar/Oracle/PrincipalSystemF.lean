module

public import Hstar.Oracle.PrincipalTypes
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.ChurchReadback
import Hstar.Oracle.OrderSystemF

/-! # Two interpretations of a single erased program -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Principal
open SystemF
open SystemF.Certificate (val project Derives natTy)

local notation "ap" => Behavior.app
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "S" => (Algebra.denote Term.s : Behavior)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "W" => embed (Algebra.denote Term.w)

def interp {n : Nat} (ρ : Fin n → Completion) : Ty n → Completion
  | .var i => ρ i
  | .arr a b => arr (interp ρ a) (interp ρ b)
  | .all b => all fun r => interp (Fin.cases r ρ) b

theorem rename {n m : Nat} (a : Ty n) (σ : Fin n → Fin m) (ρ : Fin m → Completion) :
    interp ρ (a.rename σ) = interp (fun i => ρ (σ i)) a := by
  induction a generalizing m with
  | var i => rfl
  | arr a b ha hb => simp only [Ty.rename, interp, ha, hb]
  | all b ih =>
    simp only [Ty.rename, interp, ih]
    apply congrArg all
    funext r
    have he : (fun i => Fin.cases r ρ (liftRenaming σ i)) =
        Fin.cases r (fun i => ρ (σ i)) := by
      funext i
      exact Fin.cases rfl (fun j => by simp only [liftRenaming, Fin.cases_succ]) i
    rw [he]

theorem subst {n m : Nat} (a : Ty n) (σ : Fin n → Ty m) (ρ : Fin m → Completion) :
    interp ρ (a.subst σ) = interp (fun i => interp ρ (σ i)) a := by
  induction a generalizing m with
  | var i => rfl
  | arr a b ha hb => simp only [Ty.subst, interp, ha, hb]
  | all b ih =>
    simp only [Ty.subst, interp, ih]
    apply congrArg all
    funext r
    have he : (fun i => interp (Fin.cases r ρ) (Ty.liftSubst σ i)) =
        Fin.cases r (fun i => interp ρ (σ i)) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      simp only [Ty.liftSubst, Fin.cases_succ, rename]
    rw [he]

theorem instantiate {n : Nat} (b : Ty (n + 1)) (a : Ty n) (ρ : Fin n → Completion) :
    interp ρ (b.instantiate a) = interp (Fin.cases (interp ρ a) ρ) b := by
  rw [Ty.instantiate, subst]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i


def Bounded {n m : ℕ} (Γ : Fin m → Ty n) (ρ : Fin n → Completion) (e : Behavior) : Prop :=
  ∀ i, embed (ap (val (project i)) e) ≤ interp ρ (Γ i)

theorem fundamental {n m : ℕ} {Γ : Fin m → Ty n} {p : Behavior} {a : Ty n}
    (h : Derives Γ p a) (ρ : Fin n → Completion) (e : Behavior) (he : Bounded Γ ρ e) :
    embed (ap p e) ≤ interp ρ a := by
  induction h generalizing e with
  | head => exact he 0
  | drop _ ih =>
    rw [Behavior.comp_apply]
    apply ih
    intro i
    have hi := he i.succ
    simp only [Fin.cases_succ, Certificate.project_succ] at hi
    exact hi
  | bind _ ih =>
    rw [interp, arr_iff, app_right]
    apply iSup_le
    intro x
    rw [Certificate.bind_apply]
    apply ih
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [project, Fin.cases_zero, Certificate.head_pair]
      exact x.property
    simp only [Fin.cases_succ, Certificate.project_succ, Certificate.tail_pair]
    exact he j
  | apply _ _ hf hx =>
    have hs (f g x : Behavior) : ap (ap (ap S f) g) x =
        ap (ap f x) (ap g x) := Algebra.s_apply _ _ _
    rw [hs, ← app_embed]
    exact (maps_iff _ _ _).mp (hf ρ e he) _ (hx ρ e he)
  | generalize _ ih =>
    rw [interp, all_iff]
    intro r
    apply ih
    intro i
    simp only [rename, Fin.cases_succ]
    exact he i
  | specialize a _ ih =>
    rw [instantiate]
    exact (all_iff _ _).mp (ih ρ e he) (interp ρ a)

theorem nat_eq : interp Fin.elim0 natTy = V := all_iterator

theorem joint {t : Tm 0 0} (h : HasType Fin.elim0 t (.arr natTy natTy)) :
    let f := embed (Certificate.close (val (Certificate.erase t)))
    app f V ≤ V ∧ Church.Total f := by
  have hh := fundamental (Certificate.translate h) Fin.elim0 I (fun i => Fin.elim0 i)
  rw [interp, nat_eq, arr_iff] at hh
  exact ⟨hh, OrderTests.canary h⟩

/-- Type abstraction and two different instantiations erase to self-application. -/
def diagonal : Tm 0 0 :=
  .lam natTy (.tlam (.app (.tapp (.var 0) (.arr (.var 0) (.var 0))) (.tapp (.var 0) (.var 0))))

theorem diagonal_typed : HasType Fin.elim0 diagonal (.arr natTy natTy) := by
  apply HasType.lam
  apply HasType.tlam
  apply HasType.app (a := .arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0)))
  · apply HasType.tapp (b := .arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0)))
    exact HasType.var 0
  · apply HasType.tapp (b := .arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0)))
    exact HasType.var 0

theorem diagonal_eq : embed (Certificate.close (val (Certificate.erase diagonal))) =
    app W (embed I) := by
  rw [app_embed]
  apply congrArg embed
  apply Behavior.ext
  intro x
  change ap (Certificate.eval (.lam _ _) I) x = _
  rw [Certificate.eval_lam]
  simp only [Certificate.eval, Certificate.erase]
  change ap (ap (ap S (val Certificate.headT)) (val Certificate.headT)) _ = _
  rw [show ∀ f g e : Behavior, ap (ap (ap S f) g) e = ap (ap f e) (ap g e)
    from fun _ _ _ => Algebra.s_apply _ _ _, Certificate.head_pair]
  have hw : ap (ap (Algebra.denote .w) I) x = ap (ap I x) x := Algebra.w_apply I x
  rw [hw, show ap I x = x from Algebra.identity_apply x]

theorem diagonal_joint : app (app W (embed I)) V ≤ V ∧ Church.Total (app W (embed I)) :=
  diagonal_eq ▸ joint diagonal_typed

end Hstar.Observation.Completion.Principal
