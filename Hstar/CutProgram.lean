module

public import Hstar.ProjectionNormalForms
public import Hstar.LambdaSubstitution

/-!
# Finite programs with explicit projection nodes

Projection nodes retain the construction of a finite eta cut. They compile
to the existing SKJ basis, and are not new semantic primitives. Retaining
these nodes lets normalization certificates record successive refinements
without expanding and then rediscovering the projection's lambda code.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

inductive CutProgram : Nat → Type where
  | var {n : Nat} : Fin n → CutProgram n
  | bot {n : Nat} : CutProgram n
  | top {n : Nat} : CutProgram n
  | app {n : Nat} : CutProgram n → CutProgram n → CutProgram n
  | join {n : Nat} : CutProgram n → CutProgram n → CutProgram n
  | lam {n : Nat} : CutProgram (n + 1) → CutProgram n
  | kon {n : Nat} : CutProgram n → CutProgram n
  | cut {n : Nat} : EtaProjection → CutProgram n → CutProgram n

namespace CutProgram

def toExpr {n : Nat} : CutProgram n → Expr (Fin n)
  | .var v => .var v
  | .bot => .const .bottom
  | .top => .const .top
  | .app f x => .app f.toExpr x.toExpr
  | .join f x => .app (.app (.const .j) f.toExpr) x.toExpr
  | .lam b => (b.toExpr.rename LambdaKappa.unbind).abstract
  | .kon b => .app (.const .k) b.toExpr
  | .cut p b => .app (.const p.compile) b.toExpr

def denote {n : Nat} (env : Fin n → Behavior) (t : CutProgram n) : Behavior :=
  Algebra.eval env t.toExpr

def compile (t : CutProgram 0) : Term := (t.toExpr.rename Fin.elim0).close

theorem denote_compile (t : CutProgram 0) :
    (Algebra.denote t.compile : Behavior) = t.denote Fin.elim0 := by
  rw [compile, Algebra.denote_close, Algebra.eval_rename]
  congr 1
  funext i
  exact Fin.elim0 i

theorem denote_lam_apply {n : Nat} (env : Fin n → Behavior) (b : CutProgram (n + 1))
    (x : Behavior) : Observation.Behavior.app ((CutProgram.lam b).denote env) x =
      b.denote (Fin.cases x env) := by
  change Algebra.app (Algebra.eval env ((b.toExpr.rename LambdaKappa.unbind).abstract)) x = _
  rw [Algebra.abstract_apply, Algebra.eval_rename]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem denote_kon_apply {n : Nat} (env : Fin n → Behavior) (b : CutProgram n)
    (x : Behavior) : Observation.Behavior.app ((CutProgram.kon b).denote env) x =
      b.denote env := Algebra.k_apply _ _

theorem denote_bot {n : Nat} (env : Fin n → Behavior) :
    (CutProgram.bot : CutProgram n).denote env = ⊥ := Observation.Behavior.denote_bottom

theorem denote_top {n : Nat} (env : Fin n → Behavior) :
    (CutProgram.top : CutProgram n).denote env = ⊤ := Observation.Behavior.denote_top

theorem denote_join {n : Nat} (f x : CutProgram n) (env : Fin n → Behavior) :
    (CutProgram.join f x).denote env = f.denote env ⊔ x.denote env := Algebra.j_apply _ _

theorem denote_app {n : Nat} (f x : CutProgram n) (env : Fin n → Behavior) :
    (CutProgram.app f x).denote env = Observation.Behavior.app (f.denote env) (x.denote env) := rfl

theorem denote_cut {n : Nat} (p : EtaProjection) (t : CutProgram n) (env : Fin n → Behavior) :
    (CutProgram.cut p t).denote env = Observation.Behavior.app p.denote (t.denote env) := by
  change Algebra.app (Algebra.denote p.compile) _ = _
  rw [EtaProjection.denote_compile]
  rfl

def rename {n m : Nat} (ρ : Fin n → Fin m) : CutProgram n → CutProgram m
  | .var v => .var (ρ v)
  | .bot => .bot
  | .top => .top
  | .app f x => .app (f.rename ρ) (x.rename ρ)
  | .join f x => .join (f.rename ρ) (x.rename ρ)
  | .lam b => .lam (b.rename (LambdaKappa.liftRen ρ))
  | .kon b => .kon (b.rename ρ)
  | .cut p b => .cut p (b.rename ρ)

theorem denote_rename {n m : Nat} (t : CutProgram n) (ρ : Fin n → Fin m)
    (env : Fin m → Behavior) : (t.rename ρ).denote env = t.denote (fun i => env (ρ i)) := by
  induction t generalizing m with
  | var => rfl
  | bot => rfl
  | top => rfl
  | app f x hf hx => exact congrArg₂ Observation.Behavior.app (hf _ _) (hx _ _)
  | join f x hf hx => rw [rename, denote_join, denote_join, hf, hx]
  | lam b hb =>
    apply Observation.Behavior.ext
    intro x
    rw [rename, denote_lam_apply, denote_lam_apply, hb]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  | kon b hb =>
    apply Observation.Behavior.ext
    intro x
    rw [rename, denote_kon_apply, denote_kon_apply, hb]
  | cut p b hb => rw [rename, denote_cut, denote_cut, hb]

def liftSub {n m : Nat} (σ : Fin n → CutProgram m) : Fin (n + 1) → CutProgram (m + 1) :=
  Fin.cases (.var 0) (fun v => (σ v).rename Fin.succ)

def subst {n m : Nat} (σ : Fin n → CutProgram m) : CutProgram n → CutProgram m
  | .var v => σ v
  | .bot => .bot
  | .top => .top
  | .app f x => .app (f.subst σ) (x.subst σ)
  | .join f x => .join (f.subst σ) (x.subst σ)
  | .lam b => .lam (b.subst (liftSub σ))
  | .kon b => .kon (b.subst σ)
  | .cut p b => .cut p (b.subst σ)

theorem denote_subst {n m : Nat} (t : CutProgram n) (σ : Fin n → CutProgram m)
    (env : Fin m → Behavior) : (t.subst σ).denote env =
      t.denote (fun i => (σ i).denote env) := by
  induction t generalizing m with
  | var => rfl
  | bot => rfl
  | top => rfl
  | app f x hf hx => exact congrArg₂ Observation.Behavior.app (hf _ _) (hx _ _)
  | join f x hf hx => rw [subst, denote_join, denote_join, hf, hx]
  | lam b hb =>
    apply Observation.Behavior.ext
    intro x
    rw [subst, denote_lam_apply, denote_lam_apply, hb]
    congr 1
    funext i
    exact Fin.cases rfl (fun j => denote_rename (σ j) Fin.succ (Fin.cases x env)) i
  | kon b hb =>
    apply Observation.Behavior.ext
    intro x
    rw [subst, denote_kon_apply, denote_kon_apply, hb]
  | cut p b hb => rw [subst, denote_cut, denote_cut, hb]

def substZero {n : Nat} (b : CutProgram (n + 1)) (x : CutProgram n) : CutProgram n :=
  b.subst (Fin.cases x .var)

theorem denote_substZero {n : Nat} (b : CutProgram (n + 1)) (x : CutProgram n)
    (env : Fin n → Behavior) : (b.substZero x).denote env =
      b.denote (Fin.cases (x.denote env) env) := by
  rw [substZero, denote_subst]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

def ofLambda {n : Nat} : LambdaKappa n → CutProgram n
  | .var v => .var v
  | .bot => .bot
  | .top => .top
  | .app f x => .app (ofLambda f) (ofLambda x)
  | .join f x => .join (ofLambda f) (ofLambda x)
  | .lam b => .lam (ofLambda b)
  | .kon b => .kon (ofLambda b)

theorem toExpr_ofLambda {n : Nat} (t : LambdaKappa n) : (ofLambda t).toExpr = t.toExpr := by
  induction t with
  | var => rfl
  | bot => rfl
  | top => rfl
  | app f x hf hx => simp only [ofLambda, toExpr, LambdaKappa.toExpr, hf, hx]
  | join f x hf hx => simp only [ofLambda, toExpr, LambdaKappa.toExpr, hf, hx]
  | lam b hb => simp only [ofLambda, toExpr, LambdaKappa.toExpr, hb]
  | kon b hb => simp only [ofLambda, toExpr, LambdaKappa.toExpr, hb]

theorem denote_ofLambda {n : Nat} (t : LambdaKappa n) (env : Fin n → Behavior) :
    (ofLambda t).denote env = t.denote env := congrArg (Algebra.eval env) (toExpr_ofLambda t)

def apps {n : Nat} (f : CutProgram n) (xs : List (CutProgram n)) : CutProgram n :=
  xs.foldl .app f

theorem denote_apps {n : Nat} (f : CutProgram n) (xs : List (CutProgram n))
    (env : Fin n → Behavior) : (f.apps xs).denote env =
      Observation.Behavior.applyList (f.denote env) (xs.map (CutProgram.denote env)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

/-- A decidable sufficient class of terms identically BOT. The body of a
BOT cut is unrestricted and need not normalize. -/
def isZero {n : Nat} : CutProgram n → Bool
  | .bot => true
  | .cut .bot _ => true
  | _ => false

theorem denote_isZero {n : Nat} (t : CutProgram n) (h : t.isZero = true)
    (env : Fin n → Behavior) : t.denote env = ⊥ := by
  cases t with
  | bot => exact denote_bot env
  | cut p b =>
    cases p with
    | bot => rw [denote_cut, EtaProjection.denote, Observation.Behavior.bot_apply]
    | identity | join | arrow => cases h
  | var | top | app | join | lam | kon => cases h

theorem values_zero {n : Nat} (zs : List (CutProgram n))
    (h : ∀ z ∈ zs, z.isZero = true) (env : Fin n → Behavior) :
    zs.map (CutProgram.denote env) = List.replicate zs.length (⊥ : Behavior) := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ]
    exact congrArg₂ List.cons (z.denote_isZero (h z (by simp)) env)
      (ih (fun z hz => h z (by simp [hz])))

end CutProgram
end Hstar
