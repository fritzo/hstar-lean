module

public import Hstar.LambdaSubstitution

/-!
# Finite Böhm approximants

The datatype permits joins at every node. A fuel-bounded source normalizer
returns only such finite trees, replacing unexplored computation by BOT.
This module proves soundness of the approximation, not its completeness.
-/

@[expose] public section

namespace Hstar

mutual

inductive Bohm : Nat → Type where
  | bot {n : Nat} : Bohm n
  | top {n : Nat} : Bohm n
  | join {n : Nat} : Bohm n → Bohm n → Bohm n
  | lam {n : Nat} : Bohm (n + 1) → Bohm n
  | kon {n : Nat} : Bohm n → Bohm n
  | head {n : Nat} : Fin n → BohmArgs n → Bohm n

inductive BohmArgs : Nat → Type where
  | nil {n : Nat} : BohmArgs n
  | cons {n : Nat} : Bohm n → BohmArgs n → BohmArgs n

end

mutual

def Bohm.toLambda {n : Nat} : Bohm n → LambdaKappa n
  | .bot => .bot
  | .top => .top
  | .join x y => .join (x.toLambda) (y.toLambda)
  | .lam body => .lam body.toLambda
  | .kon body => .kon body.toLambda
  | .head v args => LambdaKappa.head v args.toList

def BohmArgs.toList {n : Nat} : BohmArgs n → List (LambdaKappa n)
  | .nil => []
  | .cons x xs => x.toLambda :: xs.toList

end

namespace BohmArgs

def snoc {n : Nat} : BohmArgs n → Bohm n → BohmArgs n
  | .nil, x => .cons x .nil
  | .cons y ys, x => .cons y (snoc ys x)

theorem snoc_toList {n : Nat} (args : BohmArgs n) (x : Bohm n) :
    (args.snoc x).toList = args.toList ++ [x.toLambda] :=
  match args with
  | .nil => rfl
  | .cons y ys => congrArg (List.cons y.toLambda) (snoc_toList ys x)

end BohmArgs

mutual

theorem Bohm.normal_toLambda {n : Nat} (t : Bohm n) : LambdaKappa.Normal t.toLambda :=
  match t with
  | .bot => .bot
  | .top => .top
  | .join x y => .join x.normal_toLambda y.normal_toLambda
  | .lam body => .lam body.normal_toLambda
  | .kon body => .kon body.normal_toLambda
  | .head v args => .head v args.toList args.normal_toList

theorem BohmArgs.normal_toList {n : Nat} (args : BohmArgs n) :
    ∀ t ∈ args.toList, LambdaKappa.Normal t :=
  match args with
  | .nil => by intro t ht; cases ht
  | .cons x xs => by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact x.normal_toLambda
    · exact xs.normal_toList t ht

end

namespace Bohm

open Observation (Behavior)

def denote {n : Nat} (env : Fin n → Behavior) (t : Bohm n) : Behavior :=
  LambdaKappa.denote env t.toLambda

def compile (t : Bohm 0) : Term := t.toLambda.compile

theorem denote_compile (t : Bohm 0) :
    (Algebra.denote t.compile : Behavior) = denote Fin.elim0 t :=
  LambdaKappa.denote_compile t.toLambda

@[simp] theorem denote_bot {n : Nat} (env : Fin n → Behavior) :
    denote env .bot = ⊥ := Observation.Behavior.denote_bottom

@[simp] theorem denote_top {n : Nat} (env : Fin n → Behavior) :
    denote env .top = ⊤ := Observation.Behavior.denote_top

theorem denote_join {n : Nat} (env : Fin n → Behavior) (x y : Bohm n) :
    denote env (.join x y) = denote env x ⊔ denote env y := LambdaKappa.denote_join _ _ _

theorem denote_lam_apply {n : Nat} (env : Fin n → Behavior) (body : Bohm (n + 1))
    (x : Behavior) :
    Observation.Behavior.app (denote env (.lam body)) x = denote (Fin.cases x env) body :=
  LambdaKappa.denote_lam_apply _ _ _

theorem denote_kon_apply {n : Nat} (env : Fin n → Behavior) (body : Bohm n) (x : Behavior) :
    Observation.Behavior.app (denote env (.kon body)) x = denote env body :=
  LambdaKappa.denote_kon_apply _ _ _

theorem toLambda_head_append {n : Nat} (v : Fin n) (args : BohmArgs n) (x : Bohm n) :
    toLambda (.head v (args.snoc x)) = .app (toLambda (.head v args)) x.toLambda := by
  rw [toLambda, BohmArgs.snoc_toList]
  simp only [LambdaKappa.head, List.foldl_append, List.foldl_cons, List.foldl_nil, toLambda]

theorem denote_head_append {n : Nat} (env : Fin n → Behavior) (v : Fin n)
    (args : BohmArgs n) (x : Bohm n) :
    denote env (.head v (args.snoc x)) =
      Observation.Behavior.app (denote env (.head v args)) (denote env x) :=
  congrArg (LambdaKappa.denote env) (toLambda_head_append v args x)

mutual

/-- Explore at most depth layers of source computation. -/
def approx {n : Nat} : Nat → LambdaKappa n → Bohm n
  | 0, _ => .bot
  | _depth + 1, .var v => .head v .nil
  | _depth + 1, .bot => .bot
  | _depth + 1, .top => .top
  | depth + 1, .join x y => .join (approx depth x) (approx depth y)
  | depth + 1, .lam body => .lam (approx depth body)
  | depth + 1, .kon body => .kon (approx depth body)
  | depth + 1, .app f x => applyApprox depth (approx depth f) (approx depth x)

/-- Apply two finite normal approximants, cutting off further beta computation. -/
def applyApprox {n : Nat} : Nat → Bohm n → Bohm n → Bohm n
  | 0, _, _ => .bot
  | _depth + 1, .bot, _ => .bot
  | _depth + 1, .top, _ => .top
  | _depth + 1, .head v args, x => .head v (args.snoc x)
  | depth + 1, .join f g, x => .join (applyApprox depth f x) (applyApprox depth g x)
  | depth + 1, .lam body, x => approx depth (body.toLambda.substZero x.toLambda)
  | depth + 1, .kon body, _ => approx depth body.toLambda

end

theorem sound (depth : Nat) :
    (∀ {n} (t : LambdaKappa n) (env : Fin n → Behavior),
      denote env (approx depth t) ≤ LambdaKappa.denote env t) ∧
    (∀ {n} (f x : Bohm n) (env : Fin n → Behavior),
      denote env (applyApprox depth f x) ≤ Observation.Behavior.app (denote env f) (denote env x)) := by
  induction depth with
  | zero =>
    constructor
    · intro n t env
      change denote env .bot ≤ _
      rw [denote_bot]
      exact _root_.bot_le
    · intro n f x env
      change denote env .bot ≤ _
      rw [denote_bot]
      exact _root_.bot_le
  | succ depth ih =>
    constructor
    · intro n t env
      cases t with
      | var v => exact le_rfl
      | bot => exact le_rfl
      | top => exact le_rfl
      | join x y =>
        change denote env (.join (approx depth x) (approx depth y)) ≤ _
        rw [denote_join, LambdaKappa.denote_join]
        exact sup_le_sup (ih.1 x env) (ih.1 y env)
      | lam body =>
        apply Algebra.le_of_app_le
        intro x
        change Observation.Behavior.app (denote env (.lam (approx depth body))) x ≤
          Observation.Behavior.app (LambdaKappa.denote env (.lam body)) x
        rw [denote_lam_apply, LambdaKappa.denote_lam_apply]
        exact ih.1 body _
      | kon body =>
        apply Algebra.le_of_app_le
        intro x
        change Observation.Behavior.app (denote env (.kon (approx depth body))) x ≤
          Observation.Behavior.app (LambdaKappa.denote env (.kon body)) x
        rw [denote_kon_apply, LambdaKappa.denote_kon_apply]
        exact ih.1 body _
      | app f x =>
        exact (ih.2 _ _ env).trans (Observation.Behavior.app_mono (ih.1 f env) (ih.1 x env))
    · intro n f x env
      cases f with
      | bot =>
        change denote env .bot ≤ _
        rw [denote_bot]
        exact _root_.bot_le
      | top =>
        change denote env .top ≤ Observation.Behavior.app (denote env .top) (denote env x)
        rw [denote_top, Observation.Behavior.top_apply]
      | head v args => exact (denote_head_append env v args x).le
      | join f g =>
        change denote env (.join (applyApprox depth f x) (applyApprox depth g x)) ≤ _
        rw [denote_join, denote_join, Observation.Behavior.sup_app]
        exact sup_le_sup (ih.2 f x env) (ih.2 g x env)
      | lam body =>
        exact (ih.1 _ env).trans_eq (LambdaKappa.denote_beta env body.toLambda x.toLambda).symm
      | kon body => exact (ih.1 _ env).trans_eq (denote_kon_apply env body (denote env x)).symm

theorem approx_le {n : Nat} (depth : Nat) (t : LambdaKappa n) (env : Fin n → Behavior) :
    denote env (approx depth t) ≤ LambdaKappa.denote env t := (sound depth).1 t env

end Bohm
end Hstar
