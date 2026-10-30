module

public import Hstar.ProjectionComposition
public import Hstar.ProjectionNormalForms
public import Hstar.LambdaSubstitution

/-!
# Finite projection decorations

Every node of a source lambda-kappa program can carry an eta projection.
The decorations compile to finite SKJ expressions. Substitution retains the
same decorated argument at all occurrences of a bound variable; composing
root decorations stays in the finite projection syntax.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

inductive EtaCut : {n : Nat} → LambdaKappa n → Type where
  | var {n : Nat} (p : EtaProjection) (v : Fin n) : EtaCut (.var v)
  | bot {n : Nat} (p : EtaProjection) : EtaCut (.bot : LambdaKappa n)
  | top {n : Nat} (p : EtaProjection) : EtaCut (.top : LambdaKappa n)
  | app {n : Nat} {f x : LambdaKappa n} (p : EtaProjection) :
      EtaCut f → EtaCut x → EtaCut (.app f x)
  | join {n : Nat} {f x : LambdaKappa n} (p : EtaProjection) :
      EtaCut f → EtaCut x → EtaCut (.join f x)
  | lam {n : Nat} {b : LambdaKappa (n + 1)} (p : EtaProjection) : EtaCut b → EtaCut (.lam b)
  | kon {n : Nat} {b : LambdaKappa n} (p : EtaProjection) : EtaCut b → EtaCut (.kon b)

namespace EtaCut

def toExpr {n : Nat} {t : LambdaKappa n} : EtaCut t → Expr (Fin n)
  | .var p v => .app (.const p.compile) (.var v)
  | .bot p => .app (.const p.compile) (.const .bottom)
  | .top p => .app (.const p.compile) (.const .top)
  | .app p f x => .app (.const p.compile) (.app f.toExpr x.toExpr)
  | .join p f x => .app (.const p.compile) (.app (.app (.const .j) f.toExpr) x.toExpr)
  | .lam p b => .app (.const p.compile) ((b.toExpr.rename LambdaKappa.unbind).abstract)
  | .kon p b => .app (.const p.compile) (.app (.const .k) b.toExpr)

def denote {n : Nat} {t : LambdaKappa n} (d : EtaCut t) (env : Fin n → Behavior) : Behavior :=
  Algebra.eval env d.toExpr

def compile {t : LambdaKappa 0} (d : EtaCut t) : Term :=
  (d.toExpr.rename Fin.elim0).close

theorem denote_compile {t : LambdaKappa 0} (d : EtaCut t) :
    (Algebra.denote d.compile : Behavior) = d.denote Fin.elim0 := by
  rw [compile, Algebra.denote_close, Algebra.eval_rename]
  congr 1
  funext i
  exact Fin.elim0 i

def lambdaValue {n : Nat} {b : LambdaKappa (n + 1)} (d : EtaCut b)
    (env : Fin n → Behavior) : Behavior :=
  Algebra.eval env ((d.toExpr.rename LambdaKappa.unbind).abstract)

theorem lambdaValue_apply {n : Nat} {b : LambdaKappa (n + 1)} (d : EtaCut b)
    (env : Fin n → Behavior) (x : Behavior) :
    Observation.Behavior.app (d.lambdaValue env) x = d.denote (Fin.cases x env) := by
  change Algebra.app (Algebra.eval env ((d.toExpr.rename LambdaKappa.unbind).abstract)) x = _
  rw [Algebra.abstract_apply, Algebra.eval_rename]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem denote_var {n : Nat} (p : EtaProjection) (v : Fin n) (env : Fin n → Behavior) :
    (EtaCut.var p v).denote env = Observation.Behavior.app p.denote (env v) := by
  change Observation.Behavior.app (Algebra.denote p.compile) (env v) = _
  rw [EtaProjection.denote_compile]

theorem denote_bot {n : Nat} (p : EtaProjection) (env : Fin n → Behavior) :
    (EtaCut.bot p : EtaCut (.bot : LambdaKappa n)).denote env = ⊥ := by
  change Observation.Behavior.app (Algebra.denote p.compile) (Algebra.denote .bottom) = _
  rw [EtaProjection.denote_compile, Observation.Behavior.denote_bottom, EtaProjection.strict]

theorem denote_top {n : Nat} (p : EtaProjection) (env : Fin n → Behavior) :
    (EtaCut.top p : EtaCut (.top : LambdaKappa n)).denote env =
      if p.topFlag then ⊤ else ⊥ := by
  change Observation.Behavior.app (Algebra.denote p.compile) (Algebra.denote .top) = _
  rw [EtaProjection.denote_compile, Observation.Behavior.denote_top, EtaProjection.top_value]

theorem denote_app {n : Nat} {f x : LambdaKappa n} (p : EtaProjection)
    (df : EtaCut f) (dx : EtaCut x) (env : Fin n → Behavior) :
    (EtaCut.app p df dx).denote env =
      Observation.Behavior.app p.denote (Observation.Behavior.app (df.denote env) (dx.denote env)) := by
  change Observation.Behavior.app (Algebra.denote p.compile) _ = _
  rw [EtaProjection.denote_compile]
  rfl

theorem denote_join {n : Nat} {f x : LambdaKappa n} (p : EtaProjection)
    (df : EtaCut f) (dx : EtaCut x) (env : Fin n → Behavior) :
    (EtaCut.join p df dx).denote env =
      Observation.Behavior.app p.denote (df.denote env ⊔ dx.denote env) := by
  change Observation.Behavior.app (Algebra.denote p.compile)
    (Algebra.app (Algebra.app (Algebra.denote .j) _) _) = _
  rw [EtaProjection.denote_compile, Algebra.j_apply]
  rfl

theorem denote_lam {n : Nat} {b : LambdaKappa (n + 1)} (p : EtaProjection)
    (d : EtaCut b) (env : Fin n → Behavior) :
    (EtaCut.lam p d).denote env = Observation.Behavior.app p.denote (d.lambdaValue env) := by
  change Observation.Behavior.app (Algebra.denote p.compile) _ = _
  rw [EtaProjection.denote_compile]
  rfl

theorem denote_kon {n : Nat} {b : LambdaKappa n} (p : EtaProjection)
    (d : EtaCut b) (env : Fin n → Behavior) :
    (EtaCut.kon p d).denote env = Observation.Behavior.app p.denote
      (Observation.Behavior.app (Algebra.denote .k) (d.denote env)) := by
  change Observation.Behavior.app (Algebra.denote p.compile) _ = _
  rw [EtaProjection.denote_compile]
  rfl

def mask {n : Nat} {t : LambdaKappa n} (q : EtaProjection) : EtaCut t → EtaCut t
  | .var p v => .var (q.compose p) v
  | .bot p => .bot (q.compose p)
  | .top p => .top (q.compose p)
  | .app p f x => .app (q.compose p) f x
  | .join p f x => .join (q.compose p) f x
  | .lam p b => .lam (q.compose p) b
  | .kon p b => .kon (q.compose p) b

theorem denote_mask {n : Nat} {t : LambdaKappa n} (q : EtaProjection) (d : EtaCut t)
    (env : Fin n → Behavior) :
    (d.mask q).denote env = Observation.Behavior.app q.denote (d.denote env) := by
  cases d <;> simp only [mask, denote, toExpr, Algebra.eval,
    EtaProjection.denote_compile, EtaProjection.denote_compose,
    Algebra.comp_apply] <;> rfl

def bare {n : Nat} (t : LambdaKappa n) : EtaCut t :=
  match t with
  | .var v => .var .identity v
  | .bot => .bot .identity
  | .top => .top .identity
  | .app f x => .app .identity (bare f) (bare x)
  | .join f x => .join .identity (bare f) (bare x)
  | .lam b => .lam .identity (bare b)
  | .kon b => .kon .identity (bare b)

theorem denote_bare {n : Nat} (t : LambdaKappa n) (env : Fin n → Behavior) :
    (bare t).denote env = t.denote env := by
  induction t with
  | var v => exact (denote_var _ v env).trans (Observation.Behavior.identity_apply _)
  | bot =>
    rw [bare, denote_bot]
    exact Observation.Behavior.denote_bottom.symm
  | top =>
    rw [bare, denote_top]
    exact Observation.Behavior.denote_top.symm
  | app f x hf hx =>
    rw [bare, denote_app, EtaProjection.denote, Observation.Behavior.identity_apply, hf, hx]
    rfl
  | join f x hf hx =>
    rw [bare, denote_join, EtaProjection.denote, Observation.Behavior.identity_apply, hf, hx,
      LambdaKappa.denote_join]
  | lam b hb =>
    rw [bare, denote_lam, EtaProjection.denote, Observation.Behavior.identity_apply]
    apply Observation.Behavior.ext
    intro x
    rw [lambdaValue_apply, LambdaKappa.denote_lam_apply, hb]
  | kon b hb =>
    rw [bare, denote_kon, EtaProjection.denote, Observation.Behavior.identity_apply, hb]
    rfl

def rename {n m : Nat} {t : LambdaKappa n} (ρ : Fin n → Fin m) :
    EtaCut t → EtaCut (t.rename ρ)
  | .var p v => .var p (ρ v)
  | .bot p => .bot p
  | .top p => .top p
  | .app p f x => .app p (f.rename ρ) (x.rename ρ)
  | .join p f x => .join p (f.rename ρ) (x.rename ρ)
  | .lam p b => .lam p (b.rename (LambdaKappa.liftRen ρ))
  | .kon p b => .kon p (b.rename ρ)

theorem denote_rename {n m : Nat} {t : LambdaKappa n} (d : EtaCut t)
    (ρ : Fin n → Fin m) (env : Fin m → Behavior) :
    (d.rename ρ).denote env = d.denote (fun i => env (ρ i)) := by
  induction d generalizing m with
  | var p v => rfl
  | bot p => simp only [LambdaKappa.rename, rename, denote_bot]
  | top p => simp only [LambdaKappa.rename, rename, denote_top]
  | app p f x hf hx =>
    dsimp only [LambdaKappa.rename, rename]
    rw [denote_app, denote_app, hf, hx]
  | join p f x hf hx =>
    dsimp only [LambdaKappa.rename, rename]
    rw [denote_join, denote_join, hf, hx]
  | lam p b hb =>
    dsimp only [LambdaKappa.rename, rename]
    rw [denote_lam, denote_lam]
    congr 1
    apply Observation.Behavior.ext
    intro x
    rw [lambdaValue_apply, lambdaValue_apply, hb]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  | kon p b hb =>
    dsimp only [LambdaKappa.rename, rename]
    rw [denote_kon, denote_kon, hb]

def subst {n m : Nat} {t : LambdaKappa n} (d : EtaCut t)
    (σ : Fin n → LambdaKappa m) (ds : ∀ i, EtaCut (σ i)) : EtaCut (t.subst σ) :=
  match d with
  | .var p v => (ds v).mask p
  | .bot p => .bot p
  | .top p => .top p
  | .app p f x => .app p (f.subst σ ds) (x.subst σ ds)
  | .join p f x => .join p (f.subst σ ds) (x.subst σ ds)
  | .lam p b => .lam p (b.subst (LambdaKappa.liftSub σ)
      (fun i => Fin.cases (.var .identity 0) (fun j => (ds j).rename Fin.succ) i))
  | .kon p b => .kon p (b.subst σ ds)

theorem denote_subst {n m : Nat} {t : LambdaKappa n} (d : EtaCut t)
    (σ : Fin n → LambdaKappa m) (ds : ∀ i, EtaCut (σ i)) (env : Fin m → Behavior) :
    (d.subst σ ds).denote env = d.denote (fun i => (ds i).denote env) := by
  induction d generalizing m with
  | var p v => simp only [LambdaKappa.subst, subst, denote_var, denote_mask]
  | bot p => simp only [LambdaKappa.subst, subst, denote_bot]
  | top p => simp only [LambdaKappa.subst, subst, denote_top]
  | app p f x hf hx =>
    dsimp only [LambdaKappa.subst, subst]
    rw [denote_app, denote_app, hf, hx]
  | join p f x hf hx =>
    dsimp only [LambdaKappa.subst, subst]
    rw [denote_join, denote_join, hf, hx]
  | lam p b hb =>
    dsimp only [LambdaKappa.subst, subst]
    rw [denote_lam, denote_lam]
    congr 1
    apply Observation.Behavior.ext
    intro x
    rw [lambdaValue_apply, lambdaValue_apply, hb]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (denote_var _ _ _).trans (Observation.Behavior.identity_apply _)
    · exact (ds j).denote_rename Fin.succ (Fin.cases x env)
  | kon p b hb =>
    dsimp only [LambdaKappa.subst, subst]
    rw [denote_kon, denote_kon, hb]

def substZero {n : Nat} {b : LambdaKappa (n + 1)} {x : LambdaKappa n}
    (db : EtaCut b) (dx : EtaCut x) : EtaCut (b.substZero x) := by
  unfold LambdaKappa.substZero
  apply db.subst
  intro i
  exact Fin.cases dx (fun j => .var .identity j) i

theorem denote_substZero {n : Nat} {b : LambdaKappa (n + 1)} {x : LambdaKappa n}
    (db : EtaCut b) (dx : EtaCut x) (env : Fin n → Behavior) :
    (db.substZero dx).denote env = db.denote (Fin.cases (dx.denote env) env) := by
  have h := denote_subst db (Fin.cases x LambdaKappa.var)
    (fun i => Fin.cases dx (fun j => EtaCut.var .identity j) i) env
  apply h.trans
  congr 1
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact (denote_var _ _ _).trans (Observation.Behavior.identity_apply _)

end EtaCut
end Hstar
