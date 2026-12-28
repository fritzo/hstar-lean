module

public import Hstar.PartrecCompiler
public import Hstar.Church.NumeralCast
public import Hstar.SystemF.Substitution

/-! # Relational certificates for pure combinators

The program in a judgment consumes a single environment. Neither type
abstraction nor instantiation emits code. All six rules act on behaviors,
so a certificate respects observational equality of the program.
-/

@[expose] public noncomputable section

namespace Hstar.SystemF.Certificate

open Observation Observation.Behavior
open Hstar.PartrecCompiler (num natTest natTest_num)

abbrev Rel := Behavior → Behavior → Prop

def arrow (a b : Rel) : Rel :=
  fun f g => ∀ x y, a x y → b (app f x) (app g y)

def interp {n : Nat} (ρ : Fin n → Rel) : Ty n → Rel
  | .var i => ρ i
  | .arr a b => arrow (interp ρ a) (interp ρ b)
  | .all b => fun f g => ∀ r : Rel, interp (Fin.cases r ρ) b f g

theorem rename {n m : Nat} (a : Ty n) (σ : Fin n → Fin m) (ρ : Fin m → Rel) :
    interp ρ (a.rename σ) = interp (fun i => ρ (σ i)) a := by
  induction a generalizing m with
  | var i => rfl
  | arr a b ha hb => simp only [Ty.rename, interp, ha, hb]
  | all b ih =>
    funext f g
    simp only [Ty.rename, interp, ih]
    apply propext
    apply forall_congr'
    intro r
    have he : (fun i => Fin.cases r ρ (liftRenaming σ i)) =
        Fin.cases r (fun i => ρ (σ i)) := by
      funext i
      exact Fin.cases rfl (fun j => by simp only [liftRenaming, Fin.cases_succ]) i
    rw [he]

theorem subst {n m : Nat} (a : Ty n) (σ : Fin n → Ty m) (ρ : Fin m → Rel) :
    interp ρ (a.subst σ) = interp (fun i => interp ρ (σ i)) a := by
  induction a generalizing m with
  | var i => rfl
  | arr a b ha hb => simp only [Ty.subst, interp, ha, hb]
  | all b ih =>
    funext f g
    simp only [Ty.subst, interp, ih]
    apply propext
    apply forall_congr'
    intro r
    have he : (fun i => interp (Fin.cases r ρ) (Ty.liftSubst σ i)) =
        Fin.cases r (fun i => interp ρ (σ i)) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      simp only [Ty.liftSubst, Fin.cases_succ, rename]
    rw [he]

theorem instantiate {n : Nat} (b : Ty (n + 1)) (a : Ty n) (ρ : Fin n → Rel) :
    interp ρ (b.instantiate a) = interp (Fin.cases (interp ρ a) ρ) b := by
  rw [Ty.instantiate, subst]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "S" => (Algebra.denote Term.s : Behavior)

def headT : Term := .app (.app .c .identity) .k
def tailT : Term := .app (.app .c .identity) (.app .k .identity)
def bindT : Term := Expr.closeFin
  ((.app (.var 2) (.app (.app (.const .pair) (.var 0)) (.var 1)) :
    Expr (Fin 3)).bindFin.bindFin.bindFin)

def val (p : Term) : Behavior := Algebra.denote p

theorem head_pair (a e : Behavior) : app (val headT) (Algebra.pair a e) = a := by
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .c) I) K)
    (Algebra.pair a e) = _
  rw [Algebra.c_apply, Algebra.identity_apply, Algebra.pair, Algebra.pair_apply, Algebra.k_apply]

theorem tail_pair (a e : Behavior) : app (val tailT) (Algebra.pair a e) = e := by
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .c) I) (Algebra.app K I))
    (Algebra.pair a e) = _
  rw [Algebra.c_apply, Algebra.identity_apply, Algebra.pair, Algebra.pair_apply, Algebra.k_apply,
    Algebra.identity_apply]

theorem bind_apply (p e x : Behavior) :
    app (app (app (val bindT) p) e) x = app p (Algebra.pair x e) := by
  simp only [val, bindT, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval]
  rfl

def project : {m : Nat} → Fin m → Term
  | 0, i => Fin.elim0 i
  | _ + 1, i => Fin.cases headT (fun j => .app (.app .b (project j)) tailT) i

theorem project_succ {m : Nat} (i : Fin m) (e : Behavior) :
    app (val (project i.succ)) e = app (val (project i)) (app (val tailT) e) := by
  rw [project, Fin.cases_succ]
  exact Behavior.comp_apply _ _ _

/-- A combinatory derivation. The term field is already quotiented by observational equality. -/
inductive Derives : {n m : Nat} → (Fin m → Ty n) → Behavior → Ty n → Prop
  | head {n m} {Γ : Fin m → Ty n} {a} : Derives (Fin.cases a Γ) (val headT) a
  | drop {n m} {Γ : Fin m → Ty n} {a b p} : Derives Γ p b →
      Derives (Fin.cases a Γ) (Algebra.comp p (val tailT)) b
  | bind {n m} {Γ : Fin m → Ty n} {a b p} : Derives (Fin.cases a Γ) p b →
      Derives Γ (app (val bindT) p) (.arr a b)
  | apply {n m} {Γ : Fin m → Ty n} {a b p q} : Derives Γ p (.arr a b) → Derives Γ q a →
      Derives Γ (app (app S p) q) b
  | generalize {n m} {Γ : Fin m → Ty n} {b p} :
      Derives (fun i => (Γ i).rename Fin.succ) p b → Derives Γ p (.all b)
  | specialize {n m} {Γ : Fin m → Ty n} {b p} (a : Ty n) :
      Derives Γ p (.all b) → Derives Γ p (b.instantiate a)

theorem projection {n m : Nat} (Γ : Fin m → Ty n) (i : Fin m) :
    Derives Γ (val (project i)) (Γ i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    have he : Γ = Fin.cases (Γ 0) (fun j => Γ j.succ) := by
      funext j
      exact Fin.cases rfl (fun _ => by simp only [Fin.cases_succ]) j
    rw [he]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [project, Fin.cases_zero]
      exact .head
    simp only [project, Fin.cases_succ]
    exact .drop (ih _ j)

def erase {n m : Nat} : Tm n m → Term
  | .var i => project i
  | .lam _ t => .app bindT (erase t)
  | .app t u => .app (.app .s (erase t)) (erase u)
  | .tlam t => erase t
  | .tapp t _ => erase t

/-- The erased program run with a given environment. -/
def eval {n m : Nat} (t : Tm n m) (e : Behavior) := app (val (erase t)) e

theorem eval_app {n m : Nat} (t u : Tm n m) (e : Behavior) :
    eval (.app t u) e = app (eval t e) (eval u e) :=
  Algebra.s_apply _ _ _

theorem eval_lam {n m : Nat} (a : Ty n) (t : Tm n (m + 1)) (e x : Behavior) :
    app (eval (.lam a t) e) x = eval t (Algebra.pair x e) :=
  bind_apply _ _ _

theorem eval_rename {n m p q : Nat} (t : Tm n m) (σ : Fin n → Fin p) (τ : Fin m → Fin q)
    (e d : Behavior) (h : ∀ i, app (val (project (τ i))) d = app (val (project i)) e) :
    eval (t.rename σ τ) d = eval t e := by
  induction t generalizing p q e d with
  | var i => exact h i
  | app t u ht hu => rw [Tm.rename, eval_app, eval_app, ht σ τ e d h, hu σ τ e d h]
  | lam a t ih =>
    apply Behavior.ext
    intro x
    rw [Tm.rename, eval_lam, eval_lam]
    apply ih
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [liftRenaming, Fin.cases_zero, project, head_pair]
    simp only [liftRenaming, Fin.cases_succ, project_succ, tail_pair]
    exact h j
  | tlam t ih => exact ih (liftRenaming σ) τ e d h
  | tapp t a ih => exact ih σ τ e d h

theorem eval_subst {n m p q : Nat} (t : Tm n m) (σ : Fin n → Ty p) (τ : Fin m → Tm p q)
    (e d : Behavior) (h : ∀ i, eval (τ i) d = app (val (project i)) e) :
    eval (t.subst σ τ) d = eval t e := by
  induction t generalizing p q e d with
  | var i => exact h i
  | app t u ht hu => rw [Tm.subst, eval_app, eval_app, ht σ τ e d h, hu σ τ e d h]
  | lam a t ih =>
    apply Behavior.ext
    intro x
    rw [Tm.subst, eval_lam, eval_lam]
    apply ih
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change app (val (project (0 : Fin (_ + 1)))) (Algebra.pair x d) =
        app (val (project (0 : Fin (_ + 1)))) (Algebra.pair x e)
      simp only [project, Fin.cases_zero, head_pair]
    simp only [Fin.cases_succ, project_succ, tail_pair]
    rw [← h]
    apply eval_rename
    intro k
    rw [project_succ, tail_pair]
  | tlam t ih =>
    apply ih (Ty.liftSubst σ) (fun i => (τ i).rename Fin.succ id) e d
    intro i
    rw [← h]
    exact eval_rename _ _ _ _ _ (fun _ => rfl)
  | tapp t a ih => exact ih σ τ e d h

/-- Erasure preserves term and type beta even before typing. -/
theorem beta_term {n m : Nat} (a : Ty n) (t : Tm n (m + 1)) (u : Tm n m) (e : Behavior) :
    eval (.app (.lam a t) u) e = eval (t.instantiateTerm u) e := by
  rw [eval_app, eval_lam, Tm.instantiateTerm]
  symm
  apply eval_subst
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [project, Fin.cases_zero, head_pair]
  simp only [Fin.cases_succ, project_succ, tail_pair]
  rfl

theorem beta_type {n m : Nat} (t : Tm (n + 1) m) (a : Ty n) (e : Behavior) :
    eval (.tapp (.tlam t) a) e = eval (t.instantiateType a) e := by
  change eval t e = _
  rw [Tm.instantiateType]
  exact (eval_subst (p := n) (q := m) t (Fin.cases a Ty.var) Tm.var e e (fun _ => rfl)).symm

/-- Uniform translation into finite derivations, including impredicative instantiation. -/
theorem translate {n m : Nat} {Γ : Fin m → Ty n} {t : Tm n m} {a : Ty n}
    (ht : HasType Γ t a) : Derives Γ (val (erase t)) a := by
  induction ht with
  | var i => exact projection _ i
  | lam _ ih => exact .bind ih
  | app _ _ hf hx => exact .apply hf hx
  | tlam _ ih => exact .generalize ih
  | tapp a _ ih => exact .specialize a ih

def Related {n m : Nat} (Γ : Fin m → Ty n) (ρ : Fin n → Rel) (e d : Behavior) : Prop :=
  ∀ i, interp ρ (Γ i) (app (val (project i)) e) (app (val (project i)) d)

theorem Derives.sound {n m : Nat} {Γ : Fin m → Ty n} {p : Behavior} {a : Ty n}
    (h : Derives Γ p a) (ρ : Fin n → Rel) (e d : Behavior) (he : Related Γ ρ e d) :
    interp ρ a (app p e) (app p d) := by
  induction h generalizing e d with
  | head => exact he 0
  | drop _ ih =>
    rw [Behavior.comp_apply, Behavior.comp_apply]
    apply ih
    intro i
    have hi := he i.succ
    simp only [Fin.cases_succ, project_succ] at hi
    exact hi
  | bind _ ih =>
    intro x y hxy
    rw [bind_apply, bind_apply]
    apply ih
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [project, Fin.cases_zero, head_pair, head_pair]
      exact hxy
    simp only [Fin.cases_succ, project_succ, tail_pair]
    exact he j
  | apply _ _ hf hx =>
    have hs (f g x : Behavior) : app (app (app S f) g) x =
        app (app f x) (app g x) := Algebra.s_apply _ _ _
    rw [hs, hs]
    exact hf ρ e d he _ _ (hx ρ e d he)
  | generalize _ ih =>
    intro r
    apply ih
    intro i
    simp only [rename, Fin.cases_succ]
    exact he i
  | specialize a _ ih =>
    rw [instantiate]
    exact ih ρ e d he _

/-- The second-order iterator type, with no primitive natural number type. -/
def natTy : Ty 0 :=
  .all (.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0)))

def church : Nat → Behavior
  | 0 => app K I
  | n + 1 => app (val ChurchNumeral.successor) (church n)

def run (a f x : Behavior) : Behavior := app (app a f) x

theorem run_zero (f x : Behavior) : run (church 0) f x = x := by
  rw [run, church, Behavior.k_apply, Behavior.identity_apply]

theorem run_succ (n : Nat) (f x : Behavior) :
    run (church (n + 1)) f x = app f (run (church n) f x) :=
  ChurchNumeral.successor_apply _ _ _

theorem decode (n : Nat) : run (church n) (val .inr) K = num n := by
  induction n with
  | zero => exact run_zero _ _
  | succ n ih => rw [run_succ, ih]; rfl

private theorem num_inj {i j : Nat} (h : num i = num j) : i = j := by
  by_contra hn
  have ht := congrArg (app (natTest i)) h
  rw [natTest_num, natTest_num, ite_eq_left rfl, ite_eq_right hn] at ht
  exact Plotkin.idB_ne_bot ht

theorem church_related (n : Nat) : interp Fin.elim0 natTy (church n) (church n) := by
  intro r f g h x y hxy
  change r (run (church n) f x) (run (church n) g y)
  induction n with
  | zero => rwa [run_zero, run_zero]
  | succ n ih =>
    rw [run_succ, run_succ]
    exact h _ _ ih

/-- A binary relation remembers the same iteration count for two arbitrary experiments. -/
theorem orbit {a b : Behavior} (hab : interp Fin.elim0 natTy a b) (f x g y : Behavior) :
    ∃ n, run a f x = run (church n) f x ∧ run b g y = run (church n) g y := by
  let r : Rel := fun u v => ∃ n, u = run (church n) f x ∧ v = run (church n) g y
  have step : arrow r r f g := by
    rintro u v ⟨n, rfl, rfl⟩
    exact ⟨n + 1, (run_succ n f x).symm, (run_succ n g y).symm⟩
  exact hab r f g step x y ⟨0, (run_zero _ _).symm, (run_zero _ _).symm⟩

/-- Exact canonicity in the observational quotient. Scott successor and zero
distinguish the common count, even for a nondeterministic candidate. -/
theorem natural_iff (a b : Behavior) :
    interp Fin.elim0 natTy a b ↔ ∃ n, a = church n ∧ b = church n := by
  constructor
  · intro h
    obtain ⟨n, ha, hb⟩ := orbit h (val .inr) K (val .inr) K
    rw [decode] at ha hb
    refine ⟨n, ?_, ?_⟩
    · apply Behavior.ext
      intro f
      apply Behavior.ext
      intro x
      obtain ⟨m, hm, eq⟩ := orbit h f x (val .inr) K
      rw [hb, decode] at eq
      rw [num_inj eq]
      exact hm
    apply Behavior.ext
    intro g
    apply Behavior.ext
    intro y
    obtain ⟨m, eq, hm⟩ := orbit h (val .inr) K g y
    rw [ha, decode] at eq
    rw [num_inj eq]
    exact hm
  rintro ⟨n, rfl, rfl⟩
  exact church_related n

/-- Apply a closed environment program to the empty environment. -/
def close (p : Behavior) : Behavior := app p I

theorem Derives.total {p : Behavior} (hp : Derives Fin.elim0 p (.arr natTy natTy)) (n : Nat) :
    ∃ m, app (close p) (church n) = church m := by
  have h := hp.sound Fin.elim0 I I (fun i => Fin.elim0 i)
  obtain ⟨m, hm, _⟩ := (natural_iff _ _).mp (h _ _ (church_related n))
  exact ⟨m, hm⟩

theorem compiled_total {t : Tm 0 0} (ht : HasType Fin.elim0 t (.arr natTy natTy)) (n : Nat) :
    ∃ m, app (val (.app (erase t) .identity)) (church n) = church m :=
  (translate ht).total n

end Hstar.SystemF.Certificate
