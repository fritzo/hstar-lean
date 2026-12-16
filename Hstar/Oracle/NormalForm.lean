module

public import Hstar.DataConstructors
import Hstar.CombinatorEquations
import Hstar.ObservationCompletion
public import Hstar.TupleProbe
import Mathlib.Data.Fin.Basic
import Hstar.NormalReadback

/-! # Pure beta-normal forms and sound closure rules

Defines `PureNormal n` (join-free, BOT/TOP-free finite beta-normal forms with
`n` free variables) and `IsNormal : Behavior → Prop`, proves closure under
neutral-term substitution, verifies all standard normal combinators and sound
unary/`PAIR` closure rules, and records counterexamples showing that binary
`B`/`C`/`S` application does not preserve normality.
-/

@[expose] public section

namespace Hstar.Oracle

open Observation (Behavior)
open Observation.Behavior

local notation "ap" => Behavior.app

mutual

/-- Finite pure beta-normal forms (no `BOT`, `TOP`, or `JOIN`) with `n` free variables. -/
inductive PureNormal : Nat → Type where
  | lam {n : Nat} : PureNormal (n + 1) → PureNormal n
  | head {n : Nat} : Fin n → PureNormalArgs n → PureNormal n

/-- Argument spines of `PureNormal`. -/
inductive PureNormalArgs : Nat → Type where
  | nil {n : Nat} : PureNormalArgs n
  | cons {n : Nat} : PureNormal n → PureNormalArgs n → PureNormalArgs n

end

namespace PureNormalArgs

def append {n : Nat} : PureNormalArgs n → PureNormalArgs n → PureNormalArgs n
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (xs.append ys)

def snoc {n : Nat} (xs : PureNormalArgs n) (y : PureNormal n) : PureNormalArgs n :=
  xs.append (.cons y .nil)

end PureNormalArgs

mutual

def PureNormal.toBohm {n : Nat} : PureNormal n → Bohm n
  | .lam body => .lam body.toBohm
  | .head v xs => .head v xs.toBohmArgs

def PureNormalArgs.toBohmArgs {n : Nat} : PureNormalArgs n → BohmArgs n
  | .nil => .nil
  | .cons x xs => .cons x.toBohm xs.toBohmArgs

end

namespace PureNormal

def denote {n : Nat} (env : Fin n → Behavior) (t : PureNormal n) : Behavior :=
  t.toBohm.denote env

def denoteArgs {n : Nat} (env : Fin n → Behavior) : PureNormalArgs n → List Behavior
  | .nil => []
  | .cons x xs => x.denote env :: denoteArgs env xs

theorem denoteArgs_append {n : Nat} (env : Fin n → Behavior) (xs ys : PureNormalArgs n) :
    denoteArgs env (xs.append ys) = denoteArgs env xs ++ denoteArgs env ys :=
  match xs with
  | .nil => rfl
  | .cons x xs => congrArg (List.cons (x.denote env)) (denoteArgs_append env xs ys)

private def toBohmList {n : Nat} : PureNormalArgs n → List (Bohm n)
  | .nil => []
  | .cons x xs => x.toBohm :: toBohmList xs

private theorem toBohmArgs_ofList {n : Nat} (xs : PureNormalArgs n) :
    xs.toBohmArgs = BohmArgs.ofList (toBohmList xs) :=
  match xs with
  | .nil => rfl
  | .cons x xs => congrArg (BohmArgs.cons x.toBohm) (toBohmArgs_ofList xs)

private theorem map_denote_toBohmList {n : Nat} (env : Fin n → Behavior) (xs : PureNormalArgs n) :
    (toBohmList xs).map (Bohm.denote env) = denoteArgs env xs :=
  match xs with
  | .nil => rfl
  | .cons x xs => congrArg (List.cons (x.denote env)) (map_denote_toBohmList env xs)

theorem denote_lam_apply {n : Nat} (env : Fin n → Behavior) (body : PureNormal (n + 1))
    (x : Behavior) :
    ap (denote env (.lam body)) x = denote (Fin.cases x env) body :=
  Bohm.denote_lam_apply env body.toBohm x

theorem denote_head {n : Nat} (env : Fin n → Behavior) (v : Fin n) (xs : PureNormalArgs n) :
    denote env (.head v xs) = applyList (env v) (denoteArgs env xs) := by
  change (Bohm.head v xs.toBohmArgs).denote env = _
  rw [toBohmArgs_ofList, Bohm.denote_head_list, map_denote_toBohmList]

mutual

def rename {n m : Nat} (ρ : Fin n → Fin m) : PureNormal n → PureNormal m
  | .lam body => .lam (body.rename (Fin.cases 0 (fun i => (ρ i).succ)))
  | .head v xs => .head (ρ v) (renameArgs ρ xs)

def renameArgs {n m : Nat} (ρ : Fin n → Fin m) : PureNormalArgs n → PureNormalArgs m
  | .nil => .nil
  | .cons x xs => .cons (x.rename ρ) (renameArgs ρ xs)

end

mutual

theorem denote_rename {n m : Nat} (t : PureNormal n) (ρ : Fin n → Fin m)
    (env : Fin m → Behavior) :
    (t.rename ρ).denote env = t.denote (fun i => env (ρ i)) := by
  match t with
  | .lam body =>
    apply Behavior.ext; intro x
    rw [rename, denote_lam_apply, denote_lam_apply, denote_rename]
    congr 1; funext i
    exact Fin.cases rfl (fun _ => rfl) i
  | .head v xs =>
    rw [rename, denote_head, denote_head, denote_renameArgs]

theorem denote_renameArgs {n m : Nat} (xs : PureNormalArgs n) (ρ : Fin n → Fin m)
    (env : Fin m → Behavior) :
    denoteArgs env (renameArgs ρ xs) = denoteArgs (fun i => env (ρ i)) xs := by
  match xs with
  | .nil => rfl
  | .cons x xs =>
    exact congrArg₂ List.cons (denote_rename x ρ env) (denote_renameArgs xs ρ env)

end

/-- Lift a neutral-term substitution under one binder. -/
def liftNeutral {n m : Nat} (σ : Fin n → Fin m × PureNormalArgs m) :
    Fin (n + 1) → Fin (m + 1) × PureNormalArgs (m + 1) :=
  Fin.cases (0, .nil) fun i => ((σ i).1.succ, renameArgs Fin.succ (σ i).2)

mutual

/-- Substitute neutral terms `v ↦ head (σ v).1 (σ v).2` into a pure normal form. -/
def substNeutral {n m : Nat} (σ : Fin n → Fin m × PureNormalArgs m) :
    PureNormal n → PureNormal m
  | .lam body => .lam (body.substNeutral (liftNeutral σ))
  | .head v xs => .head (σ v).1 ((σ v).2.append (substNeutralArgs σ xs))

def substNeutralArgs {n m : Nat} (σ : Fin n → Fin m × PureNormalArgs m) :
    PureNormalArgs n → PureNormalArgs m
  | .nil => .nil
  | .cons x xs => .cons (x.substNeutral σ) (substNeutralArgs σ xs)

end

mutual

theorem denote_substNeutral {n m : Nat} (t : PureNormal n)
    (σ : Fin n → Fin m × PureNormalArgs m) (env : Fin m → Behavior) :
    (t.substNeutral σ).denote env =
      t.denote (fun i => applyList (env (σ i).1) (denoteArgs env (σ i).2)) := by
  match t with
  | .lam body =>
    apply Behavior.ext; intro x
    rw [substNeutral, denote_lam_apply, denote_lam_apply, denote_substNeutral]
    congr 1; funext i
    refine Fin.cases rfl (fun j => ?_) i
    simp only [liftNeutral, Fin.cases_succ]
    rw [denote_renameArgs]
    rfl
  | .head v xs =>
    rw [substNeutral, denote_head, denote_head, denoteArgs_append, applyList_append,
      denote_substNeutralArgs]

theorem denote_substNeutralArgs {n m : Nat} (xs : PureNormalArgs n)
    (σ : Fin n → Fin m × PureNormalArgs m) (env : Fin m → Behavior) :
    denoteArgs env (substNeutralArgs σ xs) =
      denoteArgs (fun i => applyList (env (σ i).1) (denoteArgs env (σ i).2)) xs := by
  match xs with
  | .nil => rfl
  | .cons x xs =>
    exact congrArg₂ List.cons (denote_substNeutral x σ env) (denote_substNeutralArgs xs σ env)

end

/-- Apply a pure normal form to a neutral argument `head v ys`, staying normal. -/
def applyNeutral {n : Nat} (t : PureNormal n) (v : Fin n) (ys : PureNormalArgs n) :
    PureNormal n :=
  match t with
  | .lam body => body.substNeutral (Fin.cases (v, ys) (fun i => (i, .nil)))
  | .head w xs => .head w (xs.snoc (.head v ys))

theorem denote_applyNeutral {n : Nat} (t : PureNormal n) (v : Fin n) (ys : PureNormalArgs n)
    (env : Fin n → Behavior) :
    (t.applyNeutral v ys).denote env =
      ap (t.denote env) (applyList (env v) (denoteArgs env ys)) := by
  cases t with
  | lam body =>
    rw [applyNeutral, denote_substNeutral, denote_lam_apply]
    congr 1; funext i
    exact Fin.cases rfl (fun _ => rfl) i
  | head w xs =>
    rw [applyNeutral, denote_head, denote_head, PureNormalArgs.snoc, denoteArgs_append,
      applyList_append]
    simp only [denoteArgs, applyList, denote_head]

/-- Embed a closed pure normal form into any variable scope. -/
def weaken {n : Nat} (t : PureNormal 0) : PureNormal n := t.rename Fin.elim0

theorem denote_weaken {n : Nat} (t : PureNormal 0) (env : Fin n → Behavior) :
    t.weaken.denote env = t.denote Fin.elim0 := by
  rw [weaken, denote_rename]
  congr 1; funext i; exact Fin.elim0 i

end PureNormal

/-- A behavior is normal if it is the denotation of a closed pure beta-normal form. -/
def IsNormal (x : Behavior) : Prop :=
  ∃ t : PureNormal 0, x = t.denote Fin.elim0

namespace IsNormal

private def var {n : Nat} (v : Fin n) : PureNormal n := .head v .nil

private theorem b_app (f g x : Behavior) :
    ap (ap (ap (Algebra.denote .b) f) g) x = ap f (ap g x) :=
  Algebra.b_apply (D := Behavior) f g x

private theorem pair_app (x y f : Behavior) :
    ap (ap (ap (Algebra.denote .pair) x) y) f = ap (ap f x) y :=
  Algebra.pair_apply (D := Behavior) x y f

private theorem box_app (x f : Behavior) :
    ap (ap (Algebra.denote .box) x) f = ap f x :=
  Behavior.box_apply x f

private theorem inl_app (a x y : Behavior) :
    ap (ap (ap (Algebra.denote .inl) a) x) y = ap x a :=
  Behavior.inl_apply a x y

private theorem inr_app (a x y : Behavior) :
    ap (ap (ap (Algebra.denote .inr) a) x) y = ap y a :=
  Behavior.inr_apply a x y

/-! ## Closed normal combinators -/

theorem identity : IsNormal (Algebra.denote .identity) := by
  refine ⟨.lam (var 0), ?_⟩
  apply Behavior.ext; intro x
  rw [Behavior.identity_apply, PureNormal.denote_lam_apply, var, PureNormal.denote_head]
  rfl

theorem k : IsNormal (Algebra.denote .k) := by
  refine ⟨.lam (.lam (var 1)), ?_⟩
  apply Behavior.ext; intro x; apply Behavior.ext; intro y
  rw [Behavior.k_apply, PureNormal.denote_lam_apply, PureNormal.denote_lam_apply,
    var, PureNormal.denote_head]
  rfl

theorem falseSelector : IsNormal Behavior.falseSelector := by
  refine ⟨.lam (.lam (var 0)), ?_⟩
  apply Behavior.ext; intro x; apply Behavior.ext; intro y
  rw [Behavior.falseSelector_apply, PureNormal.denote_lam_apply, PureNormal.denote_lam_apply,
    var, PureNormal.denote_head]
  rfl

theorem b : IsNormal (Algebra.denote .b) := by
  refine ⟨.lam (.lam (.lam (.head 2 (.cons (.head 1 (.cons (var 0) .nil)) .nil)))), ?_⟩
  apply Behavior.ext; intro f; apply Behavior.ext; intro g; apply Behavior.ext; intro x
  rw [b_app, PureNormal.denote_lam_apply, PureNormal.denote_lam_apply,
    PureNormal.denote_lam_apply, PureNormal.denote_head]
  rfl

theorem c : IsNormal (Algebra.denote .c) := by
  refine ⟨.lam (.lam (.lam (.head 2 (.cons (var 0) (.cons (var 1) .nil))))), ?_⟩
  apply Behavior.ext; intro f; apply Behavior.ext; intro g; apply Behavior.ext; intro x
  rw [Behavior.tran_apply, PureNormal.denote_lam_apply, PureNormal.denote_lam_apply,
    PureNormal.denote_lam_apply, PureNormal.denote_head]
  rfl

theorem s : IsNormal (Algebra.denote .s) := by
  refine ⟨.lam (.lam (.lam (.head 2 (.cons (var 0)
    (.cons (.head 1 (.cons (var 0) .nil)) .nil))))), ?_⟩
  apply Behavior.ext; intro f; apply Behavior.ext; intro g; apply Behavior.ext; intro x
  rw [Behavior.subs_apply, PureNormal.denote_lam_apply, PureNormal.denote_lam_apply,
    PureNormal.denote_lam_apply, PureNormal.denote_head]
  rfl

theorem w : IsNormal (Algebra.denote .w) := by
  refine ⟨.lam (.lam (.head 1 (.cons (var 0) (.cons (var 0) .nil)))), ?_⟩
  apply Behavior.ext; intro f; apply Behavior.ext; intro x
  rw [Behavior.copy_apply, PureNormal.denote_lam_apply, PureNormal.denote_lam_apply,
    PureNormal.denote_head]
  rfl

theorem box : IsNormal (Algebra.denote .box) := by
  refine ⟨.lam (.lam (.head 0 (.cons (var 1) .nil))), ?_⟩
  apply Behavior.ext; intro x; apply Behavior.ext; intro f
  rw [box_app, PureNormal.denote_lam_apply, PureNormal.denote_lam_apply,
    PureNormal.denote_head]
  rfl

theorem pair : IsNormal (Algebra.denote .pair) := by
  refine ⟨.lam (.lam (.lam (.head 0 (.cons (var 2) (.cons (var 1) .nil))))), ?_⟩
  apply Behavior.ext; intro x; apply Behavior.ext; intro y; apply Behavior.ext; intro f
  rw [pair_app, PureNormal.denote_lam_apply, PureNormal.denote_lam_apply,
    PureNormal.denote_lam_apply, PureNormal.denote_head]
  rfl

theorem inl : IsNormal (Algebra.denote .inl) := by
  refine ⟨.lam (.lam (.lam (.head 1 (.cons (var 2) .nil)))), ?_⟩
  apply Behavior.ext; intro x; apply Behavior.ext; intro f; apply Behavior.ext; intro g
  rw [inl_app, PureNormal.denote_lam_apply, PureNormal.denote_lam_apply,
    PureNormal.denote_lam_apply, PureNormal.denote_head]
  rfl

theorem inr : IsNormal (Algebra.denote .inr) := by
  refine ⟨.lam (.lam (.lam (.head 0 (.cons (var 2) .nil)))), ?_⟩
  apply Behavior.ext; intro x; apply Behavior.ext; intro f; apply Behavior.ext; intro g
  rw [inr_app, PureNormal.denote_lam_apply, PureNormal.denote_lam_apply,
    PureNormal.denote_lam_apply, PureNormal.denote_head]
  rfl

/-! ## Sound unary and `PAIR` closure rules -/

theorem app_k {x : Behavior} (hx : IsNormal x) : IsNormal (ap (Algebra.denote .k) x) := by
  rcases hx with ⟨t, rfl⟩
  refine ⟨.lam t.weaken, ?_⟩
  apply Behavior.ext; intro y
  rw [Behavior.k_apply, PureNormal.denote_lam_apply, PureNormal.denote_weaken]

theorem app_inl {x : Behavior} (hx : IsNormal x) : IsNormal (ap (Algebra.denote .inl) x) := by
  rcases hx with ⟨t, rfl⟩
  refine ⟨.lam (.lam (.head 1 (.cons t.weaken .nil))), ?_⟩
  apply Behavior.ext; intro f; apply Behavior.ext; intro g
  rw [inl_app, PureNormal.denote_lam_apply, PureNormal.denote_lam_apply,
    PureNormal.denote_head]
  simp only [PureNormal.denoteArgs, PureNormal.denote_weaken, applyList]
  rfl

theorem app_inr {x : Behavior} (hx : IsNormal x) : IsNormal (ap (Algebra.denote .inr) x) := by
  rcases hx with ⟨t, rfl⟩
  refine ⟨.lam (.lam (.head 0 (.cons t.weaken .nil))), ?_⟩
  apply Behavior.ext; intro f; apply Behavior.ext; intro g
  rw [inr_app, PureNormal.denote_lam_apply, PureNormal.denote_lam_apply,
    PureNormal.denote_head]
  simp only [PureNormal.denoteArgs, PureNormal.denote_weaken, applyList]
  rfl

theorem app_box {x : Behavior} (hx : IsNormal x) : IsNormal (ap (Algebra.denote .box) x) := by
  rcases hx with ⟨t, rfl⟩
  refine ⟨.lam (.head 0 (.cons t.weaken .nil)), ?_⟩
  apply Behavior.ext; intro f
  rw [box_app, PureNormal.denote_lam_apply, PureNormal.denote_head]
  simp only [PureNormal.denoteArgs, PureNormal.denote_weaken, applyList]
  rfl

theorem app_pair {x y : Behavior} (hx : IsNormal x) (hy : IsNormal y) :
    IsNormal (ap (ap (Algebra.denote .pair) x) y) := by
  rcases hx with ⟨tx, rfl⟩
  rcases hy with ⟨ty, rfl⟩
  refine ⟨.lam (.head 0 (.cons tx.weaken (.cons ty.weaken .nil))), ?_⟩
  apply Behavior.ext; intro f
  rw [pair_app, PureNormal.denote_lam_apply, PureNormal.denote_head]
  simp only [PureNormal.denoteArgs, PureNormal.denote_weaken, applyList]
  rfl

theorem app_w {f : Behavior} (hf : IsNormal f) : IsNormal (ap (Algebra.denote .w) f) := by
  rcases hf with ⟨t, rfl⟩
  refine ⟨.lam ((t.weaken.applyNeutral 0 .nil).applyNeutral 0 .nil), ?_⟩
  apply Behavior.ext; intro x
  rw [Behavior.copy_apply, PureNormal.denote_lam_apply, PureNormal.denote_applyNeutral,
    PureNormal.denote_applyNeutral, PureNormal.denote_weaken]
  rfl

theorem app_c {f : Behavior} (hf : IsNormal f) : IsNormal (ap (Algebra.denote .c) f) := by
  rcases hf with ⟨t, rfl⟩
  refine ⟨.lam (.lam ((t.weaken.applyNeutral 0 .nil).applyNeutral 1 .nil)), ?_⟩
  apply Behavior.ext; intro g; apply Behavior.ext; intro x
  rw [Behavior.tran_apply, PureNormal.denote_lam_apply, PureNormal.denote_lam_apply,
    PureNormal.denote_applyNeutral, PureNormal.denote_applyNeutral, PureNormal.denote_weaken]
  rfl

theorem app_b {f : Behavior} (hf : IsNormal f) : IsNormal (ap (Algebra.denote .b) f) := by
  rcases hf with ⟨t, rfl⟩
  refine ⟨.lam (.lam (t.weaken.applyNeutral 1 (.cons (var 0) .nil))), ?_⟩
  apply Behavior.ext; intro g; apply Behavior.ext; intro x
  rw [b_app, PureNormal.denote_lam_apply, PureNormal.denote_lam_apply,
    PureNormal.denote_applyNeutral, PureNormal.denote_weaken]
  rfl

theorem app_s {f : Behavior} (hf : IsNormal f) : IsNormal (ap (Algebra.denote .s) f) := by
  rcases hf with ⟨t, rfl⟩
  refine ⟨.lam (.lam ((t.weaken.applyNeutral 0 .nil).applyNeutral 1 (.cons (var 0) .nil))), ?_⟩
  apply Behavior.ext; intro g; apply Behavior.ext; intro x
  rw [Behavior.subs_apply, PureNormal.denote_lam_apply, PureNormal.denote_lam_apply,
    PureNormal.denote_applyNeutral, PureNormal.denote_applyNeutral, PureNormal.denote_weaken]
  rfl

theorem app_cb {f : Behavior} (hf : IsNormal f) :
    IsNormal (ap (ap (Algebra.denote .c) (Algebra.denote .b)) f) := by
  rcases hf with ⟨t, rfl⟩
  refine ⟨.lam (.lam (.head 1 (.cons (t.weaken.applyNeutral 0 .nil) .nil))), ?_⟩
  apply Behavior.ext; intro g; apply Behavior.ext; intro x
  rw [Behavior.tran_apply, b_app, PureNormal.denote_lam_apply,
    PureNormal.denote_lam_apply, PureNormal.denote_head]
  simp only [PureNormal.denoteArgs, PureNormal.denote_applyNeutral, PureNormal.denote_weaken,
    applyList]
  rfl

theorem app_cc {f : Behavior} (hf : IsNormal f) :
    IsNormal (ap (ap (Algebra.denote .c) (Algebra.denote .c)) f) := by
  rcases hf with ⟨t, rfl⟩
  refine ⟨.lam (.lam (.head 1 (.cons (var 0) (.cons t.weaken .nil)))), ?_⟩
  apply Behavior.ext; intro g; apply Behavior.ext; intro x
  rw [Behavior.tran_apply, Behavior.tran_apply, PureNormal.denote_lam_apply,
    PureNormal.denote_lam_apply, PureNormal.denote_head]
  simp only [PureNormal.denoteArgs, var, PureNormal.denote_head, PureNormal.denote_weaken,
    applyList]
  rfl

theorem app_cs {f : Behavior} (hf : IsNormal f) :
    IsNormal (ap (ap (Algebra.denote .c) (Algebra.denote .s)) f) := by
  rcases hf with ⟨t, rfl⟩
  refine ⟨.lam (.lam (.head 1 (.cons (var 0) (.cons (t.weaken.applyNeutral 0 .nil) .nil)))), ?_⟩
  apply Behavior.ext; intro g; apply Behavior.ext; intro x
  rw [Behavior.tran_apply, Behavior.subs_apply, PureNormal.denote_lam_apply,
    PureNormal.denote_lam_apply, PureNormal.denote_head]
  simp only [PureNormal.denoteArgs, var, PureNormal.denote_head,
    PureNormal.denote_applyNeutral, PureNormal.denote_weaken, applyList]
  rfl

theorem cb : IsNormal (ap (Algebra.denote .c) (Algebra.denote .b)) := app_c b
theorem cc : IsNormal (ap (Algebra.denote .c) (Algebra.denote .c)) := app_c c
theorem cs : IsNormal (ap (Algebra.denote .c) (Algebra.denote .s)) := app_c s
theorem wb : IsNormal (ap (Algebra.denote .w) (Algebra.denote .b)) := app_w b

/-! ## Counterexamples: binary `B`/`C`/`S` application does not preserve `IsNormal` -/

private def wiCode : Observation.Code := .app .copy .ident

private theorem omega_no_succeeds {t : Observation.Code} {args : List Observation.Code}
    (h : Observation.Succeeds t args) :
    (t = .app wiCode wiCode ∨
      (t = wiCode ∧ ∃ r, args = wiCode :: r) ∨
      (t = .copy ∧ ∃ r, args = .ident :: wiCode :: r) ∨
      t = .app (.app .ident wiCode) wiCode ∨
      (t = .app .ident wiCode ∧ ∃ r, args = wiCode :: r) ∨
      (t = .ident ∧ ∃ r, args = wiCode :: wiCode :: r)) → False := by
  induction h with
  | app _ ih =>
    rintro (h | ⟨h, r, rfl⟩ | ⟨h, _⟩ | h | ⟨h, r, rfl⟩ | ⟨h, _⟩)
    · cases h; exact ih (.inr (.inl ⟨rfl, _, rfl⟩))
    · cases h; exact ih (.inr (.inr (.inl ⟨rfl, _, rfl⟩)))
    · cases h
    · cases h; exact ih (.inr (.inr (.inr (.inr (.inl ⟨rfl, _, rfl⟩)))))
    · cases h; exact ih (.inr (.inr (.inr (.inr (.inr ⟨rfl, _, rfl⟩)))))
    · cases h
  | w _ ih =>
    rintro (h | ⟨h, _⟩ | ⟨_, r, heq⟩ | h | ⟨h, _⟩ | ⟨h, _⟩)
    · cases h
    · cases h
    · cases heq; exact ih (.inr (.inr (.inr (.inl rfl))))
    · cases h
    · cases h
    · cases h
  | i _ ih =>
    rintro (h | ⟨h, _⟩ | ⟨h, _⟩ | h | ⟨h, _⟩ | ⟨_, r, heq⟩)
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases heq; exact ih (.inr (.inl ⟨rfl, _, rfl⟩))
  | top | s | k | b | j_left | j_right =>
    rintro (h | ⟨h, _⟩ | ⟨h, _⟩ | h | ⟨h, _⟩ | ⟨h, _⟩) <;> cases h

private theorem wi_eq_ofCode :
    ap (Algebra.denote .w) (Algebra.denote .identity) =
      Behavior.ofCode (.app .copy .ident) := by
  apply Behavior.ext; intro x
  rw [Behavior.copy_apply, Behavior.identity_apply]
  induction x using Quotient.inductionOn with | h c
  change Behavior.ofCode (.app c c) = Behavior.ofCode (.app (.app .copy .ident) c)
  apply le_antisymm <;> rw [← Behavior.traces_le_iff] <;> intro args ⟨n, hn⟩
  · exact ⟨n, by simp only [Observation.succeeds_app, Observation.succeeds_w, Observation.succeeds_i] at *; exact hn⟩
  · exact ⟨n, by simp only [Observation.succeeds_app, Observation.succeeds_w, Observation.succeeds_i] at hn; exact .app hn⟩

private theorem omega_eq_bot :
    ap (ap (Algebra.denote .w) (Algebra.denote .identity))
      (ap (Algebra.denote .w) (Algebra.denote .identity)) = ⊥ := by
  rw [wi_eq_ofCode]
  apply le_bot_iff.mp
  rw [← Behavior.traces_le_iff, Behavior.traces_bot]
  intro args ⟨n, hn⟩
  exact omega_no_succeeds hn (.inl rfl)

theorem b_not_preserving_normal :
    ap (ap (Algebra.denote .b) (ap (Algebra.denote .w) (Algebra.denote .identity)))
      (ap (Algebra.denote .k) (ap (Algebra.denote .w) (Algebra.denote .identity))) = ⊥ := by
  apply Behavior.ext; intro x
  rw [b_app, Behavior.k_apply, Behavior.bot_apply, omega_eq_bot]

theorem c_not_preserving_normal :
    ap (ap (Algebra.denote .c)
      (ap (Algebra.denote .k) (ap (Algebra.denote .w) (Algebra.denote .identity))))
      (ap (Algebra.denote .w) (Algebra.denote .identity)) = ⊥ := by
  apply Behavior.ext; intro x
  rw [Behavior.tran_apply, Behavior.k_apply, Behavior.bot_apply, omega_eq_bot]

theorem s_not_preserving_normal :
    ap (ap (Algebra.denote .s)
      (ap (Algebra.denote .k) (ap (Algebra.denote .w) (Algebra.denote .identity))))
      (ap (Algebra.denote .k) (ap (Algebra.denote .w) (Algebra.denote .identity))) = ⊥ := by
  apply Behavior.ext; intro x
  rw [Behavior.subs_apply, Behavior.k_apply, Behavior.bot_apply, omega_eq_bot]

end IsNormal

/-! ## Finite sound and complete 4-unary-relation Horn axiomatization of `IsNormal` -/

/-- Semantic meaning of `NORMALOP p`: `p` preserves open pure beta-normal forms. -/
def IsNormalOp (p : Behavior) : Prop :=
  ∀ {n : Nat} (t : PureNormal n),
    ∃ t' : PureNormal n, ∀ env : Fin n → Behavior, ap p (t.denote env) = t'.denote env

/-- Semantic meaning of `NORMALCPS f`:
`f k x_0 ... x_n = k (x_v a_1 ... a_m)` for some pure neutral term `head v args`. -/
def IsNormalCps (f : Behavior) : Prop :=
  ∃ (n : Nat) (v : Fin (n + 1)) (args : PureNormalArgs (n + 1)),
    ∀ (k : Behavior) (env : Fin (n + 1) → Behavior),
      applyList (ap f k) (List.ofFn (fun i : Fin (n + 1) => env i.rev)) =
        ap k ((PureNormal.head v args).denote env)

/-- Semantic meaning of `NORMALHOLE h`:
`h g k u_0 ... u_{q-1} x_0 ... x_n = k ((x_v a_1 ... a_m) (g u_0 ... u_{q-1}))`. -/
def IsNormalHole (h : Behavior) : Prop :=
  ∃ (n q : Nat) (v : Fin (n + 1)) (args : PureNormalArgs (n + 1)),
    ∀ (g k : Behavior) (uenv : Fin q → Behavior) (env : Fin (n + 1) → Behavior),
      applyList (ap (ap h g) k)
        (List.ofFn (fun i : Fin q => uenv i.rev) ++
          List.ofFn (fun i : Fin (n + 1) => env i.rev)) =
        ap k (ap ((PureNormal.head v args).denote env)
          (applyList g (List.ofFn (fun i : Fin q => uenv i.rev))))

/-- Open-normal-form preservers (`NORMALOP`) generated by `{K, C, W}` and `APP B`. -/
inductive DerivedNormalOp : Behavior → Prop where
  | k : DerivedNormalOp (Algebra.denote .k)
  | c : DerivedNormalOp (Algebra.denote .c)
  | w : DerivedNormalOp (Algebra.denote .w)
  | lift {p : Behavior} : DerivedNormalOp p → DerivedNormalOp (ap (Algebra.denote .b) p)

mutual

/-- CPS-encoded linear neutral terms (`NORMALCPS`). -/
inductive DerivedNormalCps : Behavior → Prop where
  | base : DerivedNormalCps (Algebra.denote .identity)
  | fill {h g : Behavior} :
      DerivedNormalHole h → DerivedNormal g → DerivedNormalCps (ap h g)

/-- CPS-encoded neutral terms with an argument hole (`NORMALHOLE`). -/
inductive DerivedNormalHole : Behavior → Prop where
  | openHole {f : Behavior} :
      DerivedNormalCps f →
      DerivedNormalHole
        (Algebra.comp (ap (Algebra.denote .b) f)
          (Algebra.comp (ap (Algebra.denote .c) (Algebra.denote .b))
            (ap (Algebra.denote .c) (Algebra.denote .identity))))
  | lamHole {h : Behavior} :
      DerivedNormalHole h →
      DerivedNormalHole (Algebra.comp (Algebra.denote .c) (ap (Algebra.denote .b) h))

/-- Closed pure beta-normal forms (`NORMAL`) derived from the 4-unary-relation Horn system
(at most 2 free variables per rule). -/
inductive DerivedNormal : Behavior → Prop where
  | ofCps {f : Behavior} :
      DerivedNormalCps f → DerivedNormal (ap f (Algebra.denote .identity))
  | ofOp {p f : Behavior} :
      DerivedNormalOp p → DerivedNormal f → DerivedNormal (ap p f)

end

namespace PureNormal

/-- Wrap `k` outer lambdas around a `PureNormal k`. -/
def bindLams : (k : Nat) → PureNormal k → PureNormal 0
  | 0, t => t
  | k + 1, t => bindLams k (.lam t)

private theorem ofFn_snoc_rev {k : Nat} (env : Fin (k + 1) → Behavior) :
    List.ofFn (fun i : Fin (k + 1) => env i.rev) =
      List.ofFn (fun i : Fin k => env i.rev.succ) ++ [env 0] := by
  induction k with
  | zero =>
    simp [List.ofFn_succ, List.ofFn_zero]
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := fun i : Fin (k + 1) => env i.rev.succ),
      List.cons_append]
    congr 1
    have hsub := ih (fun j : Fin (k + 1) => env j.castSucc)
    have h1 : (fun i : Fin (k + 1) => env i.succ.rev) =
        (fun i : Fin (k + 1) => env i.rev.castSucc) :=
      funext fun i => congrArg env (Fin.ext (by simp [Fin.rev]))
    have h2 : (fun i : Fin k => env i.succ.rev.succ) =
        (fun i : Fin k => env i.rev.succ.castSucc) :=
      funext fun i => congrArg env (Fin.ext (by simp [Fin.rev]))
    rw [h1, h2]
    exact hsub

theorem denote_bindLams_applyList :
    ∀ {k : Nat} (t : PureNormal k) (env : Fin k → Behavior),
      applyList ((bindLams k t).denote Fin.elim0) (List.ofFn (fun i : Fin k => env i.rev)) =
        t.denote env
  | 0, t, env => by
    have he : env = Fin.elim0 := funext fun i => Fin.elim0 i
    subst he; rfl
  | k + 1, t, env => by
    rw [bindLams, ofFn_snoc_rev, applyList_append,
      denote_bindLams_applyList (.lam t) (fun j => env j.succ)]
    change ap ((PureNormal.lam t).denote (fun j => env j.succ)) (env 0) = t.denote env
    rw [denote_lam_apply]
    congr 1; funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- Apply a closed `PureNormal 0` to all `k` bound variables in `Fin k` (outermost first). -/
def applyVars {k : Nat} (t : PureNormal 0) : PureNormal k :=
  go k (t.weaken)
where
  go : (r : Nat) → PureNormal k → PureNormal k
    | 0, acc => acc
    | r + 1, acc =>
      if h : r < k then
        go r (acc.applyNeutral ⟨r, h⟩ .nil)
      else
        acc

private theorem denote_applyVars_go {k : Nat} (env : Fin k → Behavior) :
    ∀ (r : Nat) (hr : r ≤ k) (acc : PureNormal k),
      (applyVars.go r acc).denote env =
        applyList (acc.denote env) (List.ofFn (fun i : Fin r => env ⟨r - 1 - i.val, by omega⟩))
  | 0, _, acc => rfl
  | r + 1, hr, acc => by
    have hlt : r < k := by omega
    simp only [applyVars.go, hlt, ↓reduceDIte]
    rw [denote_applyVars_go env r (by omega), denote_applyNeutral]
    rw [List.ofFn_succ]
    change applyList (ap (acc.denote env) (env ⟨r, hlt⟩)) _ =
      applyList (ap (acc.denote env) (env ⟨r + 1 - 1 - 0, _⟩)) _
    congr 1
    exact congrArg List.ofFn (funext fun i => congrArg env (Fin.ext (by simp; omega)))

theorem denote_applyVars {k : Nat} (t : PureNormal 0) (env : Fin k → Behavior) :
    (applyVars (k := k) t).denote env =
      applyList (t.denote Fin.elim0) (List.ofFn (fun i : Fin k => env i.rev)) := by
  rw [applyVars, denote_applyVars_go env k le_rfl, denote_weaken]
  congr 1; congr 1; funext i; congr 1; apply Fin.ext; simp [Fin.rev]; omega

theorem ext_ofFn {k : Nat} {a b : Behavior}
    (h : ∀ env : Fin k → Behavior,
      applyList a (List.ofFn (fun i : Fin k => env i.rev)) =
        applyList b (List.ofFn (fun i : Fin k => env i.rev))) : a = b := by
  induction k generalizing a b with
  | zero => exact h Fin.elim0
  | succ k ih =>
    apply Behavior.ext; intro x
    apply ih
    intro env
    let env' : Fin (k + 1) → Behavior := fun i =>
      if hlt : i.val < k then env ⟨i.val, hlt⟩ else x
    have hspec := h env'
    have hlist : List.ofFn (fun i : Fin (k + 1) => env' i.rev) =
        x :: List.ofFn (fun i : Fin k => env i.rev) := by
      rw [List.ofFn_succ]
      congr 1
      · simp [env', Fin.rev]
      · congr 1; funext i
        have hlt : i.succ.rev.val < k := by simp [Fin.rev]; omega
        simp only [env', hlt, ↓reduceDIte]
        exact congrArg env (Fin.ext (by simp [Fin.rev]))
    rw [hlist] at hspec
    exact hspec

theorem ext_applyList {k : Nat} {a b : Behavior}
    (h : ∀ xs : List Behavior, xs.length = k → applyList a xs = applyList b xs) : a = b := by
  apply ext_ofFn (k := k); intro env
  exact h _ (by simp)

/-! ### Soundness of `IsNormalOp`, `IsNormalCps`, `IsNormalHole` -/

private theorem b_app (f g x : Behavior) :
    ap (ap (ap (Algebra.denote .b) f) g) x = ap f (ap g x) :=
  Algebra.b_apply (D := Behavior) f g x

private theorem pair_app (x y f : Behavior) :
    ap (ap (ap (Algebra.denote .pair) x) y) f = ap (ap f x) y :=
  Algebra.pair_apply (D := Behavior) x y f

private theorem inl_app (a x y : Behavior) :
    ap (ap (ap (Algebra.denote .inl) a) x) y = ap x a :=
  Behavior.inl_apply a x y

private theorem inr_app (a x y : Behavior) :
    ap (ap (ap (Algebra.denote .inr) a) x) y = ap y a :=
  Behavior.inr_apply a x y

theorem isNormalOp_identity : IsNormalOp (Algebra.denote .identity) := fun t =>
  ⟨t, fun env => Behavior.identity_apply (t.denote env)⟩

theorem isNormalOp_k : IsNormalOp (Algebra.denote .k) := fun t =>
  ⟨.lam (t.rename Fin.succ), fun env => by
    apply Behavior.ext; intro y
    rw [Behavior.k_apply, denote_lam_apply, denote_rename]
    rfl⟩

theorem isNormalOp_c : IsNormalOp (Algebra.denote .c) := fun t =>
  ⟨.lam (.lam (((t.rename (fun i => i.succ.succ)).applyNeutral 0 .nil).applyNeutral 1 .nil)),
    fun env => by
      apply Behavior.ext; intro x; apply Behavior.ext; intro y
      rw [Behavior.tran_apply, denote_lam_apply, denote_lam_apply, denote_applyNeutral,
        denote_applyNeutral, denote_rename]
      rfl⟩

theorem isNormalOp_w : IsNormalOp (Algebra.denote .w) := fun t =>
  ⟨.lam (((t.rename Fin.succ).applyNeutral 0 .nil).applyNeutral 0 .nil), fun env => by
    apply Behavior.ext; intro x
    rw [Behavior.copy_apply, denote_lam_apply, denote_applyNeutral, denote_applyNeutral,
      denote_rename]
    rfl⟩

theorem isNormalOp_b : IsNormalOp (Algebra.denote .b) := fun t =>
  ⟨.lam (.lam ((t.rename (fun i => i.succ.succ)).applyNeutral 1 (.cons (.head 0 .nil) .nil))),
    fun env => by
      apply Behavior.ext; intro g; apply Behavior.ext; intro x
      rw [b_app, denote_lam_apply, denote_lam_apply, denote_applyNeutral, denote_rename]
      rfl⟩

theorem isNormalOp_s : IsNormalOp (Algebra.denote .s) := fun t =>
  ⟨.lam (.lam (((t.rename (fun i => i.succ.succ)).applyNeutral 0 .nil).applyNeutral 1
      (.cons (.head 0 .nil) .nil))),
    fun env => by
      apply Behavior.ext; intro g; apply Behavior.ext; intro x
      rw [Behavior.subs_apply, denote_lam_apply, denote_lam_apply, denote_applyNeutral,
        denote_applyNeutral, denote_rename]
      rfl⟩

theorem isNormalOp_inl : IsNormalOp (Algebra.denote .inl) := fun t =>
  ⟨.lam (.lam (.head 1 (.cons (t.rename (fun i => i.succ.succ)) .nil))), fun env => by
    apply Behavior.ext; intro l; apply Behavior.ext; intro r
    rw [inl_app, denote_lam_apply, denote_lam_apply, denote_head]
    simp only [denoteArgs, denote_rename, applyList]
    rfl⟩

theorem isNormalOp_inr : IsNormalOp (Algebra.denote .inr) := fun t =>
  ⟨.lam (.lam (.head 0 (.cons (t.rename (fun i => i.succ.succ)) .nil))), fun env => by
    apply Behavior.ext; intro l; apply Behavior.ext; intro r
    rw [inr_app, denote_lam_apply, denote_lam_apply, denote_head]
    simp only [denoteArgs, denote_rename, applyList]
    rfl⟩

theorem isNormalOp_pair : IsNormalOp (Algebra.denote .pair) := fun t =>
  ⟨.lam (.lam (.head 0 (.cons (t.rename (fun i => i.succ.succ)) (.cons (.head 1 .nil) .nil)))),
    fun env => by
      apply Behavior.ext; intro y; apply Behavior.ext; intro f
      rw [pair_app, denote_lam_apply, denote_lam_apply, denote_head]
      simp only [denoteArgs, denote_rename, denote_head, applyList]
      rfl⟩

theorem isNormalOp_box : IsNormalOp (Algebra.denote .box) := fun t =>
  ⟨.lam (.head 0 (.cons (t.rename Fin.succ) .nil)), fun env => by
    apply Behavior.ext; intro f
    change ap (Behavior.box (t.denote env)) f = _
    rw [Behavior.box_apply, denote_lam_apply, denote_head]
    simp only [denoteArgs, denote_rename, applyList]
    rfl⟩

theorem isNormalOp_cb : IsNormalOp (ap (Algebra.denote .c) (Algebra.denote .b)) := fun t =>
  ⟨.lam (.lam (.head 1 (.cons ((t.rename (fun i => i.succ.succ)).applyNeutral 0 .nil) .nil))),
    fun env => by
      apply Behavior.ext; intro f; apply Behavior.ext; intro x
      rw [Behavior.tran_apply, b_app, denote_lam_apply, denote_lam_apply, denote_head]
      simp only [denoteArgs, denote_applyNeutral, denote_rename, applyList]
      rfl⟩

theorem isNormalOp_app_k {x : Behavior} (hx : IsNormal x) :
    IsNormalOp (ap (Algebra.denote .k) x) := by
  rcases hx with ⟨tx, rfl⟩
  intro n t
  refine ⟨tx.weaken, fun env => ?_⟩
  rw [Behavior.k_apply, denote_weaken]

theorem isNormalOp_comp_op {p q : Behavior} (hp : IsNormalOp p) (hq : IsNormalOp q) :
    IsNormalOp (Algebra.comp p q) := by
  intro n t
  obtain ⟨tq, htq⟩ := hq t
  obtain ⟨tp, htp⟩ := hp tq
  refine ⟨tp, fun env => ?_⟩
  rw [Behavior.comp_apply, htq env, htp env]

theorem isNormalOp_pair_app {x : Behavior} (hx : IsNormal x) :
    IsNormalOp (ap (Algebra.denote .pair) x) := by
  rcases hx with ⟨tx, rfl⟩
  intro n t
  refine ⟨.lam (.head 0 (.cons tx.weaken (.cons (t.rename Fin.succ) .nil))), fun env => ?_⟩
  apply Behavior.ext; intro f
  rw [pair_app, denote_lam_apply, denote_head]
  simp only [denoteArgs, denote_weaken, denote_rename, applyList]
  rfl

theorem isNormalOp_lift {p : Behavior} (hp : IsNormalOp p) :
    IsNormalOp (ap (Algebra.denote .b) p) := by
  intro n t
  let t1 : PureNormal (n + 1) := (t.rename Fin.succ).applyNeutral 0 .nil
  obtain ⟨t', ht'⟩ := hp t1
  refine ⟨.lam t', fun env => ?_⟩
  apply Behavior.ext; intro x
  rw [b_app, denote_lam_apply, ← ht' (Fin.cases x env)]
  congr 1
  rw [denote_applyNeutral, denote_rename]
  rfl

theorem isNormalOp_toNormal {p : Behavior} (hp : IsNormalOp p) : IsNormal p := by
  obtain ⟨t', ht'⟩ := hp (.head (0 : Fin 1) .nil)
  refine ⟨.lam t', ?_⟩
  apply Behavior.ext; intro x
  rw [denote_lam_apply, ← ht' (Fin.cases x Fin.elim0), denote_head]
  rfl

theorem isNormalOp_app {p f : Behavior} (hp : IsNormalOp p) (hf : IsNormal f) :
    IsNormal (ap p f) := by
  rcases hf with ⟨tf, rfl⟩
  obtain ⟨t', ht'⟩ := hp tf
  exact ⟨t', ht' Fin.elim0⟩

theorem isNormalOp_comp {p f : Behavior} (hp : IsNormalOp p) (hf : IsNormal f) :
    IsNormal (Algebra.comp p f) := by
  have heq : Algebra.comp p f = ap (ap (Algebra.denote .b) p) f := by
    apply Behavior.ext; intro x
    rw [Behavior.comp_apply, b_app]
  rw [heq]
  exact isNormalOp_app (isNormalOp_lift hp) hf

theorem isNormalCps_base : IsNormalCps (Algebra.denote .identity) := by
  refine ⟨0, 0, .nil, fun k env => ?_⟩
  simp only [List.ofFn_succ, List.ofFn_zero, applyList, Behavior.identity_apply, denote_head,
    denoteArgs]
  rfl

theorem isNormalCps_toNormal {f : Behavior} (hf : IsNormalCps f) :
    IsNormal (ap f (Algebra.denote .identity)) := by
  rcases hf with ⟨n, v, args, hspec⟩
  refine ⟨bindLams (n + 1) (.head v args), ?_⟩
  apply ext_ofFn (k := n + 1); intro env
  rw [hspec, Behavior.identity_apply, denote_bindLams_applyList]

theorem isNormalHole_open {f : Behavior} (hf : IsNormalCps f) :
    IsNormalHole
      (Algebra.comp (ap (Algebra.denote .b) f)
        (Algebra.comp (ap (Algebra.denote .c) (Algebra.denote .b))
          (ap (Algebra.denote .c) (Algebra.denote .identity)))) := by
  rcases hf with ⟨n, v, args, hspec⟩
  refine ⟨n, 0, v, args, fun g k uenv env => ?_⟩
  simp only [List.ofFn_zero, List.nil_append, applyList]
  have h1 : ap (ap (Algebra.comp (ap (Algebra.denote .b) f)
      (Algebra.comp (ap (Algebra.denote .c) (Algebra.denote .b))
        (ap (Algebra.denote .c) (Algebra.denote .identity)))) g) k =
      ap f (Algebra.comp k (ap (ap (Algebra.denote .c) (Algebra.denote .identity)) g)) := by
    rw [Behavior.comp_apply, Behavior.comp_apply, b_app]
    congr 1
    apply Behavior.ext; intro z
    rw [Behavior.tran_apply, b_app, Behavior.comp_apply]
  rw [h1, hspec, Behavior.comp_apply, Behavior.tran_apply, Behavior.identity_apply]

theorem isNormalHole_lam {h : Behavior} (hh : IsNormalHole h) :
    IsNormalHole (Algebra.comp (Algebra.denote .c) (ap (Algebra.denote .b) h)) := by
  rcases hh with ⟨n, q, v, args, hspec⟩
  refine ⟨n, q + 1, v, args, fun g k uenv env => ?_⟩
  have hsplit : List.ofFn (fun i : Fin (q + 1) => uenv i.rev) =
      uenv (Fin.last q) :: List.ofFn (fun i : Fin q => uenv i.rev.castSucc) := by
    rw [List.ofFn_succ]
    congr 1
    exact congrArg List.ofFn (funext fun i => congrArg uenv (Fin.ext (by simp [Fin.rev])))
  rw [hsplit, List.cons_append]
  change applyList (ap (ap (ap (Algebra.comp (Algebra.denote .c) (ap (Algebra.denote .b) h)) g) k)
    (uenv (Fin.last q))) _ = _
  have hred : ap (ap (ap (Algebra.comp (Algebra.denote .c) (ap (Algebra.denote .b) h)) g) k)
      (uenv (Fin.last q)) = ap (ap h (ap g (uenv (Fin.last q)))) k := by
    rw [Behavior.comp_apply, Behavior.tran_apply, b_app]
  rw [hred, hspec (ap g (uenv (Fin.last q))) k (fun i => uenv i.castSucc) env]
  rfl

theorem isNormalHole_fill {h g : Behavior} (hh : IsNormalHole h) (hg : IsNormal g) :
    IsNormalCps (ap h g) := by
  rcases hh with ⟨n, q, v, args, hspec⟩
  rcases hg with ⟨tg, rfl⟩
  let embEnv : Fin (n + 1) → Fin (q + n + 1) := fun i => ⟨i.val, by omega⟩
  let embU : Fin q → Fin (q + n + 1) := fun i => ⟨i.val + (n + 1), by omega⟩
  refine ⟨q + n, embEnv v,
    (renameArgs embEnv args).snoc ((applyVars (k := q) tg).rename embU), fun k env => ?_⟩
  let uenv : Fin q → Behavior := fun i => env (embU i)
  let eenv : Fin (n + 1) → Behavior := fun i => env (embEnv i)
  have hlist : List.ofFn (fun i : Fin (q + n + 1) => env i.rev) =
      List.ofFn (fun i : Fin q => uenv i.rev) ++ List.ofFn (fun i : Fin (n + 1) => eenv i.rev) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      split
      · next hlt =>
        congr 1; apply Fin.ext; simp [embU, Fin.rev]; omega
      · next hge =>
        congr 1; apply Fin.ext; simp [embEnv, Fin.rev]; omega
  rw [hlist, hspec (tg.denote Fin.elim0) k uenv eenv]
  congr 1
  rw [denote_head, denote_head, PureNormalArgs.snoc, denoteArgs_append, applyList_append,
    denote_renameArgs]
  simp only [denoteArgs, applyList, denote_rename, denote_applyVars, eenv, uenv]

theorem derivedNormalOp_sound {p : Behavior} (h : DerivedNormalOp p) : IsNormalOp p := by
  induction h with
  | k => exact isNormalOp_k
  | c => exact isNormalOp_c
  | w => exact isNormalOp_w
  | lift _ ih => exact isNormalOp_lift ih

mutual

theorem derivedNormalCps_sound {f : Behavior} (h : DerivedNormalCps f) : IsNormalCps f := by
  match h with
  | .base => exact isNormalCps_base
  | .fill hh hg => exact isNormalHole_fill (derivedNormalHole_sound hh) (derivedNormal_sound hg)

theorem derivedNormalHole_sound {h : Behavior} (hh : DerivedNormalHole h) : IsNormalHole h := by
  match hh with
  | .openHole hf => exact isNormalHole_open (derivedNormalCps_sound hf)
  | .lamHole hh' => exact isNormalHole_lam (derivedNormalHole_sound hh')

theorem derivedNormal_sound {x : Behavior} (h : DerivedNormal x) : IsNormal x := by
  match h with
  | .ofCps hf => exact isNormalCps_toNormal (derivedNormalCps_sound hf)
  | .ofOp hp hf => exact isNormalOp_app (derivedNormalOp_sound hp) (derivedNormal_sound hf)

end

/-! ### Completeness of `DerivedNormal` for `IsNormal` -/

/-- `r`-fold `APP B` lift of a combinator `p`. -/
private def liftOp : Nat → Behavior → Behavior
  | 0, p => p
  | r + 1, p => ap (Algebra.denote .b) (liftOp r p)

private theorem derivedNormalOp_liftOp {p : Behavior} (hp : DerivedNormalOp p) :
    ∀ r : Nat, DerivedNormalOp (liftOp r p)
  | 0 => hp
  | r + 1 => .lift (derivedNormalOp_liftOp hp r)

private theorem liftOp_applyList :
    ∀ (r : Nat) (p f : Behavior) (xs : List Behavior),
      xs.length = r →
      applyList (ap (liftOp r p) f) xs = ap p (applyList f xs)
  | 0, _, _, [], _ => rfl
  | r + 1, p, f, x :: xs, hlen => by
    change applyList (ap (ap (ap (Algebra.denote .b) (liftOp r p)) f) x) xs = _
    rw [b_app, liftOp_applyList r p (ap f x) xs (Nat.succ.inj hlen)]
    rfl

/-- Bubble argument at `o + d` left by `d` swaps to position `o`. -/
private def bubbleBeh : Nat → Nat → Behavior → Behavior
  | 0, _, c => c
  | d + 1, o, c => bubbleBeh d o (ap (liftOp (o + d) (Algebra.denote .c)) c)

private theorem derivedNormal_bubbleBeh :
    ∀ (d o : Nat) (c : Behavior), DerivedNormal c → DerivedNormal (bubbleBeh d o c)
  | 0, _, _, hc => hc
  | d + 1, o, _, hc =>
    derivedNormal_bubbleBeh d o _ (.ofOp (derivedNormalOp_liftOp .c (o + d)) hc)

private theorem bubbleBeh_spec :
    ∀ (d o : Nat) (c : Behavior) (pre mid : List Behavior) (x : Behavior),
      pre.length = o → mid.length = d →
      applyList (bubbleBeh d o c) (pre ++ [x] ++ mid) = applyList c (pre ++ mid ++ [x])
  | 0, _, _, pre, [], _, _, _ => by simp [bubbleBeh]
  | d + 1, o, c, pre, mid, x, hpre, hmid => by
    have hsplit : mid = mid.take d ++ [mid[d]'(by omega)] := by
      have h1 := List.take_append_getElem (l := mid) (i := d) (by omega)
      have h2 : mid.take (d + 1) = mid := List.take_of_length_le (by omega)
      rw [h2] at h1; exact h1.symm
    rw [hsplit]
    have ha : pre ++ [x] ++ (mid.take d ++ [mid[d]'(by omega)]) =
        (pre ++ [x] ++ mid.take d) ++ [mid[d]'(by omega)] := by simp [List.append_assoc]
    rw [ha, bubbleBeh, applyList_append,
      bubbleBeh_spec d o _ pre (mid.take d) x hpre (by simp; omega),
      ← applyList_append]
    have hlen : (pre ++ mid.take d).length = o + d := by simp [hpre]; omega
    have hswap : applyList (ap (liftOp (o + d) (Algebra.denote .c)) c)
        ((pre ++ mid.take d) ++ [x, mid[d]'(by omega)]) =
        applyList c ((pre ++ mid.take d) ++ [mid[d]'(by omega), x]) := by
      rw [applyList_append, liftOp_applyList (o + d) _ _ _ hlen]
      conv_rhs => rw [applyList_append]
      exact Behavior.tran_apply _ _ _
    have hl : (pre ++ mid.take d ++ [x]) ++ [mid[d]'(by omega)] =
        (pre ++ mid.take d) ++ [x, mid[d]'(by omega)] := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hr : pre ++ (mid.take d ++ [mid[d]'(by omega)]) ++ [x] =
        (pre ++ mid.take d) ++ [mid[d]'(by omega), x] := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hl, hr]
    exact hswap

/-- Merge two adjacent blocks of `j` arguments starting at offset `off`. -/
private def mergeBeh : Nat → Nat → Behavior → Behavior
  | 0, _, b => b
  | j + 1, off, b =>
    mergeBeh j (off + 1) (ap (liftOp off (Algebra.denote .w)) (bubbleBeh j (off + 1) b))

private theorem derivedNormal_mergeBeh :
    ∀ (j off : Nat) (b : Behavior), DerivedNormal b → DerivedNormal (mergeBeh j off b)
  | 0, _, _, hb => hb
  | j + 1, off, b, hb =>
    derivedNormal_mergeBeh j (off + 1) _
      (.ofOp (derivedNormalOp_liftOp .w off) (derivedNormal_bubbleBeh j (off + 1) b hb))

private theorem mergeBeh_spec :
    ∀ (j off : Nat) (b : Behavior) (pre blk : List Behavior),
      pre.length = off → blk.length = j →
      applyList (mergeBeh j off b) (pre ++ blk) = applyList b (pre ++ blk ++ blk)
  | 0, _, b, pre, [], _, _ => by simp [mergeBeh]
  | j + 1, off, b, pre, x0 :: blk', hpre, hblk => by
    have hblk' : blk'.length = j := Nat.succ.inj hblk
    have hlhs : pre ++ x0 :: blk' = (pre ++ [x0]) ++ blk' := by simp
    rw [hlhs, mergeBeh, mergeBeh_spec j (off + 1) _ (pre ++ [x0]) blk' (by simp [hpre]) hblk']
    have h1 : applyList (ap (liftOp off (Algebra.denote .w)) (bubbleBeh j (off + 1) b))
        ((pre ++ [x0]) ++ blk' ++ blk') =
        applyList (bubbleBeh j (off + 1) b)
          ((pre ++ [x0]) ++ [x0] ++ blk' ++ blk') := by
      have ha : (pre ++ [x0]) ++ blk' ++ blk' = pre ++ [x0] ++ (blk' ++ blk') := by
        simp [List.append_assoc]
      rw [ha, applyList_append, applyList_append, applyList_append,
        liftOp_applyList off (Algebra.denote .w) _ pre hpre]
      simp only [applyList, Behavior.copy_apply, List.append_assoc, applyList_append]
    rw [h1, applyList_append,
      bubbleBeh_spec j (off + 1) b (pre ++ [x0]) blk' x0 (by simp [hpre]) hblk',
      ← applyList_append]
    simp [List.append_assoc]

/-- Insert `c` dummy arguments at position `pos` via `liftOp pos K`. -/
private def weakenKBeh (pos : Nat) : Nat → Behavior → Behavior
  | 0, b => b
  | c + 1, b => ap (liftOp pos (Algebra.denote .k)) (weakenKBeh pos c b)

private theorem derivedNormal_weakenKBeh (pos : Nat) :
    ∀ (c : Nat) (b : Behavior), DerivedNormal b → DerivedNormal (weakenKBeh pos c b)
  | 0, _, hb => hb
  | c + 1, b, hb =>
    .ofOp (derivedNormalOp_liftOp .k pos) (derivedNormal_weakenKBeh pos c b hb)

private theorem weakenKBeh_spec (pos : Nat) :
    ∀ (c : Nat) (b : Behavior) (pre drop : List Behavior),
      pre.length = pos → drop.length = c →
      applyList (weakenKBeh pos c b) (pre ++ drop) = applyList b pre
  | 0, b, pre, [], _, _ => by simp [weakenKBeh]
  | c + 1, b, pre, d :: ds, hpre, hd => by
    have ha : pre ++ d :: ds = (pre ++ [d]) ++ ds := by simp
    rw [ha, weakenKBeh, applyList_append, applyList_append,
      liftOp_applyList pos (Algebra.denote .k) _ pre hpre]
    simp only [applyList, Behavior.k_apply]
    rw [← applyList_append]
    exact weakenKBeh_spec pos c b pre ds hpre (Nat.succ.inj hd)

/-- Apply `lamHole` `q` times to a `DerivedNormalHole`. -/
private def iterLamHole : Nat → Behavior → Behavior
  | 0, h => h
  | q + 1, h => Algebra.comp (Algebra.denote .c) (ap (Algebra.denote .b) (iterLamHole q h))

private theorem derivedNormalHole_iterLamHole {h : Behavior} (hh : DerivedNormalHole h) :
    ∀ q : Nat, DerivedNormalHole (iterLamHole q h)
  | 0 => hh
  | q + 1 => .lamHole (derivedNormalHole_iterLamHole hh q)

private theorem iterLamHole_applyList :
    ∀ (q : Nat) (h g k : Behavior) (us : List Behavior),
      us.length = q →
      applyList (ap (ap (iterLamHole q h) g) k) us =
        ap (ap h (applyList g us)) k
  | 0, _, _, _, [], _ => rfl
  | q + 1, h, g, k, u :: us, hlen => by
    change applyList (ap (ap (ap (Algebra.comp (Algebra.denote .c)
      (ap (Algebra.denote .b) (iterLamHole q h))) g) k) u) us = _
    have hred : ap (ap (ap (Algebra.comp (Algebra.denote .c)
        (ap (Algebra.denote .b) (iterLamHole q h))) g) k) u =
        ap (ap (iterLamHole q h) (ap g u)) k := by
      rw [Behavior.comp_apply, Behavior.tran_apply, b_app]
    rw [hred, iterLamHole_applyList q h (ap g u) k us (Nat.succ.inj hlen)]
    rfl

private def openHoleComb (f : Behavior) : Behavior :=
  Algebra.comp (ap (Algebra.denote .b) f)
    (Algebra.comp (ap (Algebra.denote .c) (Algebra.denote .b))
      (ap (Algebra.denote .c) (Algebra.denote .identity)))

private theorem openHoleComb_apply (f g k : Behavior) :
    ap (ap (openHoleComb f) g) k =
      ap f (Algebra.comp k (ap (ap (Algebra.denote .c) (Algebra.denote .identity)) g)) := by
  rw [openHoleComb, Behavior.comp_apply, Behavior.comp_apply, b_app]
  congr 1
  apply Behavior.ext; intro z
  rw [Behavior.tran_apply, b_app, Behavior.comp_apply]

/-- Fold a list of closed normal arguments `gs` (each expecting `n + 1` variables) onto `CPS I`. -/
private def foldCpsArgs (n : Nat) : List Behavior → Behavior
  | [] => Algebra.denote .identity
  | g :: gs => ap (iterLamHole (n + 1) (openHoleComb (foldCpsArgs n gs))) g

private theorem derivedNormalCps_foldCpsArgs (n : Nat) :
    ∀ gs : List Behavior, (∀ g ∈ gs, DerivedNormal g) → DerivedNormalCps (foldCpsArgs n gs)
  | [], _ => .base
  | g :: gs, hgs =>
    .fill
      (derivedNormalHole_iterLamHole (.openHole (derivedNormalCps_foldCpsArgs n gs fun x hx =>
        hgs x (List.mem_cons_of_mem g hx))) (n + 1))
      (hgs g (List.mem_cons_self ..))

private theorem foldCpsArgs_spec (n : Nat) :
    ∀ (gs : List Behavior) (k y : Behavior) (blks : List (List Behavior)),
      blks.length = gs.length →
      (∀ b ∈ blks, b.length = n + 1) →
      applyList (ap (foldCpsArgs n gs) k) (blks.flatten ++ [y]) =
        ap k (applyList y (List.zipWith applyList gs blks).reverse)
  | [], k, y, [], _, _ => by
    simp [foldCpsArgs, applyList, Behavior.identity_apply]
  | g :: gs, k, y, b :: blks, hlen, hblks => by
    have hb : b.length = n + 1 := hblks b (List.mem_cons_self ..)
    have hrest : blks.length = gs.length := Nat.succ.inj hlen
    have hrestb : ∀ b' ∈ blks, b'.length = n + 1 := fun b' hb' =>
      hblks b' (List.mem_cons_of_mem b hb')
    have ha : (b :: blks).flatten ++ [y] = b ++ (blks.flatten ++ [y]) := by simp
    rw [ha, foldCpsArgs, applyList_append, iterLamHole_applyList (n + 1) _ g k b hb,
      openHoleComb_apply, foldCpsArgs_spec n gs _ y blks hrest hrestb, Behavior.comp_apply,
      Behavior.tran_apply, Behavior.identity_apply]
    simp only [List.zipWith_cons_cons, List.reverse_cons, applyList_append, applyList]

/-- Contract `m` leading blocks of size `k` onto the final block of size `k`. -/
private theorem derivedNormal_contractMany (k : Nat) :
    ∀ (m : Nat) {f f' : Behavior},
      DerivedNormal f →
      (∀ (xs : List Behavior), xs.length = k →
        applyList f' xs = applyList f ((List.replicate (m + 1) xs).flatten)) →
      DerivedNormal f'
  | 0, f, f', hf, heq => by
    have h : f' = f := by
      apply ext_applyList (k := k); intro xs hlen
      simpa using heq xs hlen
    rw [h]; exact hf
  | m + 1, f, f', hf, heq => by
    have hmerge : DerivedNormal (mergeBeh k 0 f) := derivedNormal_mergeBeh k 0 f hf
    apply derivedNormal_contractMany k m hmerge
    intro xs hxs
    rw [heq xs hxs]
    have hrep1 : (List.replicate (m + 2) xs).flatten =
        (xs ++ xs) ++ (List.replicate m xs).flatten := by
      simp [List.replicate_succ, List.append_assoc]
    have hrep2 : (List.replicate (m + 1) xs).flatten =
        xs ++ (List.replicate m xs).flatten := by
      simp [List.replicate_succ]
    have hm : applyList (mergeBeh k 0 f) xs = applyList f (xs ++ xs) := by
      simpa using mergeBeh_spec k 0 f [] xs rfl hxs
    rw [hrep1, hrep2]
    conv_lhs => rw [applyList_append]
    conv_rhs => rw [applyList_append]
    rw [hm]

mutual

def size {n : Nat} : PureNormal n → Nat
  | .lam body => body.size + 1
  | .head _ xs => sizeArgs xs + 1

def sizeArgs {n : Nat} : PureNormalArgs n → Nat
  | .nil => 0
  | .cons x xs => x.size + sizeArgs xs + 1

end

private def argsToList {n : Nat} : PureNormalArgs n → List (PureNormal n)
  | .nil => []
  | .cons x xs => x :: argsToList xs

private theorem argsToList_size {n : Nat} :
    ∀ (xs : PureNormalArgs n) (u : PureNormal n),
      u ∈ argsToList xs → u.size < sizeArgs xs + 1
  | .nil, _, hu => by cases hu
  | .cons x xs, u, hu => by
    rcases List.mem_cons.mp hu with rfl | hmem
    · simp [sizeArgs]; omega
    · have ih := argsToList_size xs u hmem
      simp [sizeArgs]; omega

private theorem denoteArgs_eq_map_argsToList {n : Nat} (env : Fin n → Behavior) :
    ∀ xs : PureNormalArgs n,
      denoteArgs env xs = (argsToList xs).map (fun u => u.denote env)
  | .nil => rfl
  | .cons x xs => congrArg (List.cons (x.denote env)) (denoteArgs_eq_map_argsToList env xs)

private theorem derivedNormal_complete_aux :
    ∀ (bound : Nat) {n : Nat} (t : PureNormal n), t.size ≤ bound → 0 < n →
      DerivedNormal ((bindLams n t).denote Fin.elim0)
  | 0, _, t, hle, _ => by cases t <;> simp [size] at hle
  | bound + 1, n, .lam body, hle, _ =>
    derivedNormal_complete_aux bound body (by simp [size] at hle; omega) (Nat.succ_pos n)
  | bound + 1, n + 1, .head v args, hle, _ => by
    let gs : List Behavior :=
      ((argsToList args).map (fun u => (bindLams (n + 1) u).denote Fin.elim0)).reverse
    have hgs : ∀ g ∈ gs, DerivedNormal g := by
      intro g hg
      rw [List.mem_reverse, List.mem_map] at hg
      rcases hg with ⟨u, hu, rfl⟩
      have hus := argsToList_size args u hu
      exact derivedNormal_complete_aux bound u (by simp [size] at hle; omega) (Nat.succ_pos n)
    let f0 : Behavior := ap (foldCpsArgs n gs) (Algebra.denote .identity)
    have hf0 : DerivedNormal f0 := .ofCps (derivedNormalCps_foldCpsArgs n gs hgs)
    let f1 : Behavior :=
      weakenKBeh (gs.length * (n + 1) + v.rev.val + 1) (n - v.rev.val)
        (weakenKBeh (gs.length * (n + 1)) v.rev.val f0)
    have hf1 : DerivedNormal f1 :=
      derivedNormal_weakenKBeh _ _ _ (derivedNormal_weakenKBeh _ _ _ hf0)
    have hf1_spec : ∀ (pre xs : List Behavior),
        pre.length = gs.length * (n + 1) → (hxs : xs.length = n + 1) →
        applyList f1 (pre ++ xs) = applyList f0 (pre ++ [xs[v.rev.val]'(by omega)]) := by
      intro pre xs hpre hxs
      let xsL := xs.take v.rev.val
      let y := xs[v.rev.val]'(by omega)
      let xsR := xs.drop (v.rev.val + 1)
      have hxs_split : xs = (xsL ++ [y]) ++ xsR := by
        rw [List.take_append_getElem (by omega), List.take_append_drop]
      have h1 : pre ++ xs = (pre ++ xsL ++ [y]) ++ xsR := by
        rw [hxs_split]; simp [List.append_assoc]
      rw [h1, weakenKBeh_spec _ (n - v.rev.val) _ (pre ++ xsL ++ [y]) xsR
        (by simp [hpre, xsL]; omega) (by simp [xsR, hxs])]
      rw [applyList_append,
        weakenKBeh_spec _ v.rev.val f0 pre xsL hpre (by simp [xsL]; omega),
        ← applyList_append]
    apply derivedNormal_contractMany (n + 1) gs.length hf1
    intro xs hxs
    let env : Fin (n + 1) → Behavior := fun i => xs[i.rev.val]'(by simp [Fin.rev]; omega)
    have hxs_eq : xs = List.ofFn (fun i : Fin (n + 1) => env i.rev) := by
      apply List.ext_getElem
      · simp [hxs]
      · intro i hi1 hi2
        rw [List.getElem_ofFn]
        simp only [env, Fin.rev_rev]
    have hrep : (List.replicate (gs.length + 1) xs).flatten =
        (List.replicate gs.length xs).flatten ++ xs := by
      rw [List.replicate_succ', List.flatten_concat]
    rw [hrep, hf1_spec _ _ (by simp [List.length_flatten, hxs]) hxs]
    rw [foldCpsArgs_spec n gs (Algebra.denote .identity) (xs[v.rev.val]'(by omega))
      (List.replicate gs.length xs) (by simp) (fun b hb => by
        rw [List.mem_replicate] at hb; exact hb.2 ▸ hxs)]
    rw [Behavior.identity_apply]
    have hzip : (List.zipWith applyList gs (List.replicate gs.length xs)).reverse =
        denoteArgs env args := by
      have hzr : ∀ (l : List Behavior),
          List.zipWith applyList l (List.replicate l.length xs) =
            l.map (fun g => applyList g xs) := by
        intro l; induction l with
        | nil => rfl
        | cons a as ih => simp [List.replicate_succ, ih]
      rw [hzr, List.map_reverse, List.reverse_reverse]
      simp only [List.map_map, denoteArgs_eq_map_argsToList]
      refine List.map_congr_left fun u _ => ?_
      change applyList ((bindLams (n + 1) u).denote Fin.elim0) xs = u.denote env
      rw [hxs_eq, denote_bindLams_applyList]
    rw [hzip]
    conv_lhs => rw [hxs_eq]
    rw [denote_bindLams_applyList, denote_head]
  | _, 0, .head v _, _, _ => Fin.elim0 v

theorem derivedNormal_complete {x : Behavior} (hx : IsNormal x) : DerivedNormal x := by
  rcases hx with ⟨t, rfl⟩
  cases t with
  | lam body => exact derivedNormal_complete_aux body.size body le_rfl (Nat.succ_pos 0)
  | head v _ => exact Fin.elim0 v

/-- The 4-unary-relation Horn system `DerivedNormal` (at most 2 free variables per rule)
is sound and complete for `IsNormal`. -/
theorem derivedNormal_iff_isNormal (x : Behavior) : DerivedNormal x ↔ IsNormal x :=
  ⟨derivedNormal_sound, derivedNormal_complete⟩

/-! ## Non-normality of `BOT`, `TOP`, `Y`, and the Böhm antichain theorem -/

private theorem toHead_of_closed (t : PureNormal 0) :
    ∃ (k : Nat) (v : Fin (k + 1)) (args : PureNormalArgs (k + 1)),
      t.denote Fin.elim0 = (bindLams (k + 1) (.head v args)).denote Fin.elim0 := by
  let rec go : ∀ {n : Nat} (u : PureNormal n), 0 < n →
      ∃ (k : Nat) (v : Fin (k + 1)) (args : PureNormalArgs (k + 1)),
        (bindLams n u).denote Fin.elim0 = (bindLams (k + 1) (.head v args)).denote Fin.elim0
    | n, .lam body, _ => go body (Nat.succ_pos n)
    | n + 1, .head v args, _ => ⟨n, v, args, rfl⟩
    | 0, .head v _, _ => Fin.elim0 v
  cases t with
  | lam body => exact go body (Nat.succ_pos 0)
  | head v _ => exact Fin.elim0 v

theorem not_isNormal_bot : ¬ IsNormal ⊥ := by
  rintro ⟨t, ht⟩
  rcases toHead_of_closed t with ⟨k, v, args, hteq⟩
  have hev := denote_bindLams_applyList (.head v args) (fun _ : Fin (k + 1) => (⊤ : Behavior))
  rw [← hteq, ← ht, applyList_bot, denote_head, applyList_top] at hev
  exact _root_.bot_ne_top hev

theorem not_isNormal_top : ¬ IsNormal ⊤ := by
  rintro ⟨t, ht⟩
  rcases toHead_of_closed t with ⟨k, v, args, hteq⟩
  have hev := denote_bindLams_applyList (.head v args) (fun _ : Fin (k + 1) => (⊥ : Behavior))
  rw [← hteq, ← ht, applyList_top, denote_head, applyList_bot] at hev
  exact _root_.top_ne_bot hev

/-- Distinct `tupleProbe` widths and spine lengths are separated by a single handler stack. -/
private theorem tupleProbe_width_len_eq {w1 w2 : Nat} {xs ys : List Behavior}
    (hx : xs.length ≤ w1) (hy : ys.length ≤ w2)
    (h : applyList (Observation.tupleProbe w1) xs ≤ applyList (Observation.tupleProbe w2) ys) :
    w1 - xs.length = w2 - ys.length := by
  by_contra hne
  let M := max w1 w2 + 1
  let stack : List Behavior := List.ofFn (fun i : Fin M =>
    if i.val = w1 - xs.length then (⊤ : Behavior) else (⊥ : Behavior))
  have hxl : w1 - xs.length < stack.length := by simp [stack, M]; omega
  have hyl : w2 - ys.length < stack.length := by simp [stack, M]; omega
  have hb := applyList_mono h stack
  have hh1 : applyList (applyList (Observation.tupleProbe w1) xs) stack =
      applyList (applyList stack[w1 - xs.length] (xs ++ stack.take (w1 - xs.length)))
        (stack.drop (w1 - xs.length + 1)) := by
    let k := w1 - xs.length
    have hlen : (xs ++ stack.take k).length = w1 := by
      rw [List.length_append, List.length_take_of_le (Nat.le_of_lt hxl)]; omega
    have hst : stack = (stack.take k ++ [stack[k]]) ++ stack.drop (k + 1) := by
      rw [List.take_append_getElem hxl, List.take_append_drop]
    conv_lhs => rw [hst, ← applyList_append, ← List.append_assoc, applyList_append,
      ← List.append_assoc, Observation.tupleProbe_apply _ hlen]
  have hh2 : applyList (applyList (Observation.tupleProbe w2) ys) stack =
      applyList (applyList stack[w2 - ys.length] (ys ++ stack.take (w2 - ys.length)))
        (stack.drop (w2 - ys.length + 1)) := by
    let k := w2 - ys.length
    have hlen : (ys ++ stack.take k).length = w2 := by
      rw [List.length_append, List.length_take_of_le (Nat.le_of_lt hyl)]; omega
    have hst : stack = (stack.take k ++ [stack[k]]) ++ stack.drop (k + 1) := by
      rw [List.take_append_getElem hyl, List.take_append_drop]
    conv_lhs => rw [hst, ← applyList_append, ← List.append_assoc, applyList_append,
      ← List.append_assoc, Observation.tupleProbe_apply _ hlen]
  rw [hh1, hh2] at hb
  have hne' : w2 - ys.length ≠ w1 - xs.length := Ne.symm hne
  simp only [stack, List.getElem_ofFn, ↓reduceIte, hne', applyList_top, applyList_bot] at hb
  exact not_le_of_gt bot_lt_top hb

/-- Level-indexed `tupleProbe` environment: variable `v` gets unique width
`(v.rev.val + 1) * (A + 1)`, invariant under adding outer binders. -/
def levelEnv (A k : Nat) (v : Fin k) : Behavior :=
  Observation.tupleProbe ((v.rev.val + 1) * (A + 1))

private theorem levelEnv_cases (A k : Nat) :
    Fin.cases (Observation.tupleProbe ((k + 1) * (A + 1))) (levelEnv A k) =
      levelEnv A (k + 1) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [levelEnv, Fin.rev]
  · simp [levelEnv, Fin.rev]

/-- Number of leading `.lam` binders. -/
def lamCount {n : Nat} : PureNormal n → Nat
  | .lam body => body.lamCount + 1
  | .head _ _ => 0

mutual

/-- Structural depth (strictly decreases on every argument after eta-expansion). -/
def depth {n : Nat} : PureNormal n → Nat
  | .lam body => body.depth + 1
  | .head _ xs => depthArgs xs + 1

def depthArgs {n : Nat} : PureNormalArgs n → Nat
  | .nil => 0
  | .cons x xs => max x.depth (depthArgs xs)

end

mutual

/-- Maximum spine length anywhere in a `PureNormal`. -/
def maxArity {n : Nat} : PureNormal n → Nat
  | .lam body => body.maxArity
  | .head _ xs => max (lengthArgs xs) (maxArityArgs xs)

def lengthArgs {n : Nat} : PureNormalArgs n → Nat
  | .nil => 0
  | .cons _ xs => lengthArgs xs + 1

def maxArityArgs {n : Nat} : PureNormalArgs n → Nat
  | .nil => 0
  | .cons x xs => max x.maxArity (maxArityArgs xs)

end

theorem denoteArgs_length {n : Nat} (env : Fin n → Behavior) (xs : PureNormalArgs n) :
    (denoteArgs env xs).length = lengthArgs xs :=
  match xs with
  | .nil => rfl
  | .cons _ xs => congrArg Nat.succ (denoteArgs_length env xs)

mutual

private theorem depth_rename {n m : Nat} (t : PureNormal n) (ρ : Fin n → Fin m) :
    (t.rename ρ).depth = t.depth :=
  match t with
  | .lam body => congrArg Nat.succ (depth_rename body _)
  | .head _ xs => congrArg Nat.succ (depthArgs_rename xs ρ)

private theorem depthArgs_rename {n m : Nat} (xs : PureNormalArgs n) (ρ : Fin n → Fin m) :
    depthArgs (renameArgs ρ xs) = depthArgs xs :=
  match xs with
  | .nil => rfl
  | .cons x ys => congrArg₂ max (depth_rename x ρ) (depthArgs_rename ys ρ)

end

private theorem lengthArgs_rename {n m : Nat} (xs : PureNormalArgs n) (ρ : Fin n → Fin m) :
    lengthArgs (renameArgs ρ xs) = lengthArgs xs :=
  match xs with
  | .nil => rfl
  | .cons _ ys => congrArg Nat.succ (lengthArgs_rename ys ρ)

mutual

private theorem maxArity_rename {n m : Nat} (t : PureNormal n) (ρ : Fin n → Fin m) :
    (t.rename ρ).maxArity = t.maxArity :=
  match t with
  | .lam body => maxArity_rename body _
  | .head _ xs => congrArg₂ max (lengthArgs_rename xs ρ) (maxArityArgs_rename xs ρ)

private theorem maxArityArgs_rename {n m : Nat} (xs : PureNormalArgs n) (ρ : Fin n → Fin m) :
    maxArityArgs (renameArgs ρ xs) = maxArityArgs xs :=
  match xs with
  | .nil => rfl
  | .cons x ys => congrArg₂ max (maxArity_rename x ρ) (maxArityArgs_rename ys ρ)

end

/-- Peel one outer binder (or eta-expand a head) into scope `n + 1`. -/
def peelOne {n : Nat} : PureNormal n → PureNormal (n + 1)
  | .lam body => body
  | .head v xs => .head v.succ ((renameArgs Fin.succ xs).snoc (.head 0 .nil))

/-- Peel `k` outer binders (eta-expanding as needed) into scope `n + k`. -/
def peelEta {n : Nat} : (k : Nat) → PureNormal n → PureNormal (n + k)
  | 0, t => t
  | k + 1, t => peelOne (peelEta k t)

/-- The list of `k` fresh `tupleProbe`s supplied when peeling `k` binders from scope `n`. -/
def freshProbes (A n : Nat) : (k : Nat) → List Behavior
  | 0 => []
  | k + 1 => freshProbes A n k ++ [Observation.tupleProbe ((n + k + 1) * (A + 1))]

private theorem denote_peelOne_levelEnv (A n : Nat) (t : PureNormal n) :
    ap (t.denote (levelEnv A n)) (Observation.tupleProbe ((n + 1) * (A + 1))) =
      (peelOne t).denote (levelEnv A (n + 1)) := by
  cases t with
  | lam body =>
    rw [peelOne, denote_lam_apply, levelEnv_cases]
  | head v xs =>
    rw [peelOne, denote_head, denote_head, PureNormalArgs.snoc, denoteArgs_append,
      applyList_append, denote_renameArgs]
    simp only [denoteArgs, applyList, denote_head, ← levelEnv_cases, Fin.cases_zero,
      Fin.cases_succ]

theorem denote_peelEta_levelEnv (A : Nat) {n : Nat} :
    ∀ (k : Nat) (t : PureNormal n),
      applyList (t.denote (levelEnv A n)) (freshProbes A n k) =
        (peelEta k t).denote (levelEnv A (n + k))
  | 0, _ => rfl
  | k + 1, t => by
    rw [freshProbes, applyList_append, denote_peelEta_levelEnv A k t, peelEta]
    exact denote_peelOne_levelEnv A (n + k) (peelEta k t)

private theorem denote_peelOne {n : Nat} (t : PureNormal n) (env : Fin (n + 1) → Behavior) :
    (peelOne t).denote env = ap (t.denote (fun i => env i.succ)) (env 0) := by
  cases t with
  | lam body =>
    rw [peelOne, denote_lam_apply]
    congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i
  | head v xs =>
    rw [peelOne, denote_head, denote_head, PureNormalArgs.snoc, denoteArgs_append,
      applyList_append, denote_renameArgs]
    rfl

private theorem denote_eq_of_peelOne_eq {n : Nat} (t u : PureNormal n)
    (h : ∀ env : Fin (n + 1) → Behavior, (peelOne t).denote env = (peelOne u).denote env) :
    ∀ env : Fin n → Behavior, t.denote env = u.denote env := by
  intro env
  apply Behavior.ext; intro x
  have h1 := h (Fin.cases x env)
  rw [denote_peelOne, denote_peelOne] at h1
  exact h1

theorem denote_eq_of_peelEta_eq {n : Nat} :
    ∀ (k : Nat) (t u : PureNormal n),
      (∀ env : Fin (n + k) → Behavior, (peelEta k t).denote env = (peelEta k u).denote env) →
      ∀ env : Fin n → Behavior, t.denote env = u.denote env
  | 0, _, _, h => h
  | k + 1, t, u, h =>
    denote_eq_of_peelEta_eq k t u (denote_eq_of_peelOne_eq (peelEta k t) (peelEta k u) h)

private theorem peelOne_head {n : Nat} (v : Fin n) (xs : PureNormalArgs n) :
    ∃ v' xs', peelOne (.head v xs) = .head v' xs' ∧
      lengthArgs xs' = lengthArgs xs + 1 ∧
      maxArityArgs xs' = maxArityArgs xs ∧
      depthArgs xs' = max (depthArgs xs) 1 := by
  refine ⟨v.succ, (renameArgs Fin.succ xs).snoc (.head 0 .nil), rfl, ?_, ?_, ?_⟩
  · have h2 : ∀ ys : PureNormalArgs (n + 1), ∀ z, lengthArgs (ys.snoc z) = lengthArgs ys + 1 := by
      let rec go2 : ∀ ys : PureNormalArgs (n + 1), ∀ z, lengthArgs (ys.snoc z) = lengthArgs ys + 1
        | .nil, _ => rfl
        | .cons _ ys, z => congrArg Nat.succ (go2 ys z)
      exact go2
    rw [h2, lengthArgs_rename]
  · have h2 : ∀ ys : PureNormalArgs (n + 1), maxArityArgs (ys.snoc (.head 0 .nil)) = maxArityArgs ys := by
      let rec go4 : ∀ ys : PureNormalArgs (n + 1), maxArityArgs (ys.snoc (.head 0 .nil)) = maxArityArgs ys
        | .nil => rfl
        | .cons x ys => by
          change max x.maxArity (maxArityArgs (ys.snoc (.head 0 .nil))) = max x.maxArity (maxArityArgs ys)
          rw [go4 ys]
      exact go4
    rw [h2, maxArityArgs_rename]
  · have h2 : ∀ ys : PureNormalArgs (n + 1), depthArgs (ys.snoc (.head 0 .nil)) = max (depthArgs ys) 1 := by
      let rec go6 : ∀ ys : PureNormalArgs (n + 1), depthArgs (ys.snoc (.head 0 .nil)) = max (depthArgs ys) 1
        | .nil => rfl
        | .cons x ys => by
          change max x.depth (depthArgs (ys.snoc (.head 0 .nil))) = max (max x.depth (depthArgs ys)) 1
          rw [go6 ys, max_assoc]
      exact go6
    rw [h2, depthArgs_rename]

theorem peelEta_isHead {n : Nat} :
    ∀ (k : Nat) (t : PureNormal n), t.lamCount ≤ k →
      ∃ v xs, peelEta k t = .head v xs ∧
        lengthArgs xs ≤ t.maxArity + k ∧
        maxArityArgs xs ≤ t.maxArity ∧
        depthArgs xs + 1 ≤ max t.depth 2 := by
  intro k
  induction k with
  | zero =>
    intro t hk
    cases t with
    | lam _ => simp [lamCount] at hk
    | head v xs =>
      refine ⟨v, xs, rfl, ?_, ?_, ?_⟩
      · simp [maxArity]
      · simp [maxArity]
      · simp [depth]
  | succ k ih =>
    intro t hk
    by_cases h0 : t.lamCount ≤ k
    · obtain ⟨v, xs, heq, hlen, hma, hd⟩ := ih t h0
      obtain ⟨v', xs', heq', hlen', hma', hd'⟩ := peelOne_head v xs
      rw [peelEta, heq]
      exact ⟨v', xs', heq', by omega, by omega, by omega⟩
    · have hl : t.lamCount = k + 1 := by omega
      -- Peel the outer `.lam` first, wait: `peelEta (k + 1) (.lam b) = peelOne (peelEta k (.lam b))`
      -- Prove `peelEta k (.lam b)` has `lamCount = 1`, `maxArity ≤ t.maxArity`, `depth ≤ t.depth - k`!
      have hlam_peel : ∀ (r : Nat) (u : PureNormal n), r ≤ u.lamCount →
          (peelEta r u).lamCount = u.lamCount - r ∧
          (peelEta r u).maxArity = u.maxArity ∧
          (peelEta r u).depth + r = u.depth := by
        intro r
        induction r with
        | zero => intro u _; exact ⟨rfl, rfl, rfl⟩
        | succ r ihr =>
          intro u hr
          obtain ⟨hl1, hm1, hd1⟩ := ihr u (by omega)
          have hpos : 0 < (peelEta r u).lamCount := by omega
          cases hpe : peelEta r u with
          | head _ _ => rw [hpe] at hpos; simp [lamCount] at hpos
          | lam b =>
            rw [hpe] at hl1 hm1 hd1
            simp only [peelEta, hpe, peelOne, lamCount, maxArity, depth] at hl1 hm1 hd1 ⊢
            exact ⟨by omega, hm1, by omega⟩
      obtain ⟨hl1, hm1, hd1⟩ := hlam_peel (k + 1) t (by omega)
      cases hpe : peelEta (k + 1) t with
      | lam _ => rw [hpe] at hl1; simp [lamCount] at hl1; omega
      | head v xs =>
        rw [hpe] at hm1 hd1
        simp only [maxArity, depth] at hm1 hd1
        exact ⟨v, xs, rfl, by omega, by omega, by omega⟩

theorem lamCount_le_depth {n : Nat} : ∀ t : PureNormal n, t.lamCount + 1 ≤ t.depth
  | .lam body => Nat.add_le_add_right (lamCount_le_depth body) 1
  | .head _ _ => Nat.succ_le_succ (Nat.zero_le _)

private theorem denoteArgs_eq_of_forall2 {n D A : Nat}
    (ih : ∀ {m : Nat} (x y : PureNormal m),
      x.depth ≤ D → y.depth ≤ D → x.maxArity + D ≤ A → y.maxArity + D ≤ A →
      x.denote (levelEnv A m) ≤ y.denote (levelEnv A m) →
      ∀ env : Fin m → Behavior, x.denote env = y.denote env)
    (env : Fin n → Behavior) :
    ∀ (xs ys : PureNormalArgs n),
      List.Forall₂ (· ≤ ·) (denoteArgs (levelEnv A n) xs) (denoteArgs (levelEnv A n) ys) →
      depthArgs xs ≤ D → depthArgs ys ≤ D →
      maxArityArgs xs + D ≤ A → maxArityArgs ys + D ≤ A →
      denoteArgs env xs = denoteArgs env ys
  | .nil, .nil, _, _, _, _, _ => rfl
  | .nil, .cons _ _, h, _, _, _, _ => by cases h
  | .cons _ _, .nil, h, _, _, _, _ => by cases h
  | .cons x xs, .cons y ys, h, hdx, hdy, hmx, hmy => by
    cases h with
    | cons hxy hrest =>
      have hxy_eq := ih x y
        (le_trans (le_max_left _ _) hdx) (le_trans (le_max_left _ _) hdy)
        (by simp only [maxArityArgs] at hmx; omega)
        (by simp only [maxArityArgs] at hmy; omega) hxy env
      have hrest_eq := denoteArgs_eq_of_forall2 ih env xs ys hrest
        (le_trans (le_max_right _ _) hdx) (le_trans (le_max_right _ _) hdy)
        (by simp only [maxArityArgs] at hmx; omega)
        (by simp only [maxArityArgs] at hmy; omega)
      exact congrArg₂ List.cons hxy_eq hrest_eq

theorem bohm_antichain_aux (D A : Nat) :
    ∀ {n : Nat} (t u : PureNormal n),
      t.depth ≤ D → u.depth ≤ D →
      t.maxArity + D ≤ A → u.maxArity + D ≤ A →
      t.denote (levelEnv A n) ≤ u.denote (levelEnv A n) →
      ∀ env : Fin n → Behavior, t.denote env = u.denote env := by
  induction D with
  | zero => intro n t _ ht _ _ _ _ _; cases t <;> simp [depth] at ht
  | succ D ih =>
    intro n t u ht hu hmt hmu hle
    let k := max t.lamCount u.lamCount
    have hk_le : k ≤ D := by
      have h1 := lamCount_le_depth t
      have h2 := lamCount_le_depth u
      omega
    obtain ⟨vt, xst, hpt, hlent, hmat, hdt⟩ := peelEta_isHead k t (le_max_left _ _)
    obtain ⟨vu, xsu, hpu, hlenu, hmau, hdu⟩ := peelEta_isHead k u (le_max_right _ _)
    have hpeel_le : (peelEta k t).denote (levelEnv A (n + k)) ≤
        (peelEta k u).denote (levelEnv A (n + k)) := by
      rw [← denote_peelEta_levelEnv, ← denote_peelEta_levelEnv]
      exact applyList_mono hle _
    rw [hpt, hpu, denote_head, denote_head] at hpeel_le
    have hlt_w : (denoteArgs (levelEnv A (n + k)) xst).length ≤ A := by
      rw [denoteArgs_length]; omega
    have hlu_w : (denoteArgs (levelEnv A (n + k)) xsu).length ≤ A := by
      rw [denoteArgs_length]; omega
    have hlt_v : (denoteArgs (levelEnv A (n + k)) xst).length ≤ (vt.rev.val + 1) * (A + 1) := by
      have : 1 ≤ vt.rev.val + 1 := Nat.succ_pos _
      exact le_trans (Nat.le_succ_of_le hlt_w) (Nat.le_mul_of_pos_left _ this)
    have hlu_v : (denoteArgs (levelEnv A (n + k)) xsu).length ≤ (vu.rev.val + 1) * (A + 1) := by
      have : 1 ≤ vu.rev.val + 1 := Nat.succ_pos _
      exact le_trans (Nat.le_succ_of_le hlu_w) (Nat.le_mul_of_pos_left _ this)
    have hdiff := tupleProbe_width_len_eq hlt_v hlu_v hpeel_le
    have hvt_eq_vu : vt = vu := by
      have hrev : vt.rev.val = vu.rev.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hstep : (vt.rev.val + 1) * (A + 1) + (A + 1) ≤ (vu.rev.val + 1) * (A + 1) := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right (A + 1) (Nat.succ_le_of_lt (Nat.succ_lt_succ hlt))
          omega
        · have hstep : (vu.rev.val + 1) * (A + 1) + (A + 1) ≤ (vt.rev.val + 1) * (A + 1) := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right (A + 1) (Nat.succ_le_of_lt (Nat.succ_lt_succ hgt))
          omega
      have : vt.rev = vu.rev := Fin.ext hrev
      simpa using congrArg Fin.rev this
    subst hvt_eq_vu
    have hargs_le : List.Forall₂ (· ≤ ·)
        (denoteArgs (levelEnv A (n + k)) xst) (denoteArgs (levelEnv A (n + k)) xsu) :=
      Observation.tupleProbe_spine_le hlt_v hlu_v hpeel_le
    have hargs_eq : ∀ env : Fin (n + k) → Behavior,
        denoteArgs env xst = denoteArgs env xsu := by
      cases D with
      | zero =>
        cases xst with
        | nil =>
          cases xsu with
          | nil => intro _; rfl
          | cons _ _ => cases hargs_le
        | cons x xs' =>
          have hmt0 : t.maxArity = 0 := by
            cases t with
            | lam b => cases b <;> simp [depth] at ht
            | head _ ys =>
              cases ys with
              | nil => rfl
              | cons y _ =>
                have : 1 ≤ y.depth := by cases y <;> simp [depth]
                simp [depth, depthArgs] at ht; omega
          have hlen_pos : 1 ≤ lengthArgs (.cons x xs') := by simp [lengthArgs]
          omega
      | succ D' =>
        intro env
        exact denoteArgs_eq_of_forall2 ih env xst xsu hargs_le
          (by omega) (by omega) (by omega) (by omega)
    exact denote_eq_of_peelEta_eq k t u fun env => by
      rw [hpt, hpu, denote_head, denote_head, hargs_eq env]

/-- Böhm's antichain theorem: comparable closed pure beta-normal forms are equal. -/
theorem isNormal_antichain {x y : Behavior} (hx : IsNormal x) (hy : IsNormal y) (hle : x ≤ y) :
    x = y := by
  rcases hx with ⟨t, rfl⟩
  rcases hy with ⟨u, rfl⟩
  let D := max t.depth u.depth
  let A := max t.maxArity u.maxArity + D
  exact bohm_antichain_aux D A t u (le_max_left _ _) (le_max_right _ _)
    (by omega) (by omega) (by
      have h0 : levelEnv A 0 = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [h0]; exact hle) Fin.elim0

private theorem denote_apply_replicate_bot {n : Nat} : (t : PureNormal n) →
    applyList (t.denote (fun _ => ⊥)) (List.replicate t.lamCount ⊥) = ⊥
  | .lam body => by
    simp only [lamCount, List.replicate_succ, applyList, denote_lam_apply]
    have h : Fin.cases (⊥ : Behavior) (fun _ : Fin n => (⊥ : Behavior)) = fun _ => ⊥ :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    rw [h]
    exact denote_apply_replicate_bot body
  | .head v xs => by
    simp only [lamCount, List.replicate_zero, denote_head, applyList_bot]

private theorem denote_apply_replicate_top {n : Nat} : (t : PureNormal n) →
    applyList (t.denote (fun _ => Top.top)) (List.replicate t.lamCount Top.top) = Top.top
  | .lam body => by
    simp only [lamCount, List.replicate_succ, applyList, denote_lam_apply]
    have h : Fin.cases (Top.top : Behavior) (fun _ : Fin n => (Top.top : Behavior)) =
        fun _ => Top.top :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    rw [h]
    exact denote_apply_replicate_top body
  | .head v xs => by
    simp only [lamCount, List.replicate_zero, denote_head, applyList_top]

/-- No closed pure beta-normal form equals `⊤`. -/
theorem isNormal_not_top_le {x : Behavior} (hx : IsNormal x) : ¬ (Top.top : Behavior) ≤ x := by
  rcases hx with ⟨t, rfl⟩
  intro hle
  have h1 := applyList_mono hle (List.replicate t.lamCount (⊥ : Behavior))
  have h0 : (Fin.elim0 : Fin 0 → Behavior) = fun _ => ⊥ := funext fun i => Fin.elim0 i
  rw [applyList_top, h0, denote_apply_replicate_bot] at h1
  exact Behavior.bot_ne_top (le_bot_iff.mp h1).symm

/-- No closed pure beta-normal form equals `⊥`. -/
theorem isNormal_not_le_bot {x : Behavior} (hx : IsNormal x) : ¬ x ≤ (⊥ : Behavior) := by
  rcases hx with ⟨t, rfl⟩
  intro hle
  have h1 := applyList_mono hle (List.replicate t.lamCount (Top.top : Behavior))
  have h0 : (Fin.elim0 : Fin 0 → Behavior) = fun _ => Top.top := funext fun i => Fin.elim0 i
  rw [applyList_bot, h0, denote_apply_replicate_top] at h1
  exact Behavior.bot_ne_top (le_bot_iff.mp h1).symm

end PureNormal

end Hstar.Oracle

