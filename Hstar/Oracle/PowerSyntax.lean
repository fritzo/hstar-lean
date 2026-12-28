module

public import Aesop.BuiltinRules
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Basic
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Bound.Init
import Mathlib.Tactic.Finiteness.Attr
import Mathlib.Tactic.SetLike

/-! # Typed substitution for numbers, predicates and their names

A name abstracts one number variable. Both quantifiers and abstraction
use the same capture-avoiding substitution. The grammar has no constants
for arbitrary subsets or external predicates.
-/

@[expose] public section
namespace Hstar.Power

inductive Base where
  | num | sets

open Base
abbrev Ctx := List Base

inductive Var : Ctx → Base → Type where
  | here {Γ : Ctx} {s : Base} : Var (s :: Γ) s
  | there {Γ : Ctx} {s t : Base} : Var Γ s → Var (t :: Γ) s

inductive Kind where
  | obj (s : Base)
  | prop

open Kind
inductive Expr : Ctx → Kind → Type where
  | var {Γ : Ctx} {s : Base} : Var Γ s → Expr Γ (.obj s)
  | zero {Γ : Ctx} : Expr Γ (.obj num)
  | succ {Γ : Ctx} : Expr Γ (.obj num) → Expr Γ (.obj num)
  | add {Γ : Ctx} : Expr Γ (.obj num) → Expr Γ (.obj num) → Expr Γ (.obj num)
  | mul {Γ : Ctx} : Expr Γ (.obj num) → Expr Γ (.obj num) → Expr Γ (.obj num)
  | eq {Γ : Ctx} : Expr Γ (.obj num) → Expr Γ (.obj num) → Expr Γ .prop
  | mem {Γ : Ctx} : Expr Γ (.obj num) → Expr Γ (.obj sets) → Expr Γ .prop
  | bot {Γ : Ctx} : Expr Γ .prop
  | meet {Γ : Ctx} : Expr Γ .prop → Expr Γ .prop → Expr Γ .prop
  | imp {Γ : Ctx} : Expr Γ .prop → Expr Γ .prop → Expr Γ .prop
  | all {Γ : Ctx} (s : Base) : Expr (s :: Γ) .prop → Expr Γ .prop
  | name {Γ : Ctx} : Expr (num :: Γ) .prop → Expr Γ (.obj sets)

abbrev Pred (Γ : Ctx) := Expr Γ .prop
abbrev Term (Γ : Ctx) (s : Base) := Expr Γ (.obj s)

variable {Γ Δ : Ctx} {s : Base} {k : Kind}

abbrev Val : Base → Type
  | num => Nat
  | sets => Nat → Prop

abbrev Den : Kind → Type
  | .obj s => Val s
  | .prop => Prop

abbrev Env (Γ : Ctx) := ∀ {s}, Var Γ s → Val s
abbrev Ren (Γ Δ : Ctx) := ∀ {s}, Var Γ s → Var Δ s
abbrev Sub (Γ Δ : Ctx) := ∀ {s}, Var Γ s → Term Δ s

def push (ρ : Env Γ) (v : Val s) : Env (s :: Γ)
  | _, .here => v
  | _, .there i => ρ i

def eval {Γ : Ctx} {k : Kind} (ρ : Env Γ) : Expr Γ k → Den k
  | .var i => ρ i
  | .zero => (0 : Nat)
  | .succ a => Nat.succ (eval ρ a)
  | .add a b => Nat.add (eval ρ a) (eval ρ b)
  | .mul a b => Nat.mul (eval ρ a) (eval ρ b)
  | .eq a b => eval ρ a = eval ρ b
  | .mem a b => (eval ρ b : Nat → Prop) (eval ρ a)
  | .bot => False
  | .meet a b => (eval ρ a : Prop) ∧ (eval ρ b : Prop)
  | .imp a b => (∀ _ : (eval ρ a : Prop), (eval ρ b : Prop))
  | .all s p => ∀ x : Val s, (eval (push ρ x) p : Prop)
  | .name p => fun x : Nat => (eval (push (s := num) ρ x) p : Prop)

def upRen (s : Base) (r : Ren Γ Δ) : Ren (s :: Γ) (s :: Δ)
  | _, .here => .here
  | _, .there i => .there (r i)

def ren {Γ Δ : Ctx} {k : Kind} (r : Ren Γ Δ) : Expr Γ k → Expr Δ k
  | .var i => .var (r i)
  | .zero => .zero
  | .succ a => .succ (ren r a)
  | .add a b => .add (ren r a) (ren r b)
  | .mul a b => .mul (ren r a) (ren r b)
  | .eq a b => .eq (ren r a) (ren r b)
  | .mem a b => .mem (ren r a) (ren r b)
  | .bot => .bot
  | .meet a b => .meet (ren r a) (ren r b)
  | .imp a b => .imp (ren r a) (ren r b)
  | .all s p => .all s (ren (upRen s r) p)
  | .name p => .name (ren (upRen num r) p)

def wk (s : Base) (p : Expr Γ k) : Expr (s :: Γ) k := ren (fun i => .there i) p

def upSub (s : Base) (σ : Sub Γ Δ) : Sub (s :: Γ) (s :: Δ)
  | _, .here => .var .here
  | _, .there i => wk s (σ i)

def sub {Γ Δ : Ctx} {k : Kind} (σ : Sub Γ Δ) : Expr Γ k → Expr Δ k
  | .var i => σ i
  | .zero => .zero
  | .succ a => .succ (sub σ a)
  | .add a b => .add (sub σ a) (sub σ b)
  | .mul a b => .mul (sub σ a) (sub σ b)
  | .eq a b => .eq (sub σ a) (sub σ b)
  | .mem a b => .mem (sub σ a) (sub σ b)
  | .bot => .bot
  | .meet a b => .meet (sub σ a) (sub σ b)
  | .imp a b => .imp (sub σ a) (sub σ b)
  | .all s p => .all s (sub (upSub s σ) p)
  | .name p => .name (sub (upSub num σ) p)

def plug (a : Term Γ s) : Sub (s :: Γ) Γ
  | _, .here => a
  | _, .there i => .var i

def atTerm (p : Expr (s :: Γ) k) (a : Term Γ s) := sub (plug a) p

theorem eval_ren (p : Expr Γ k) (r : Ren Γ Δ) (ρ : Env Δ) :
    eval ρ (ren r p) = eval (fun i => ρ (r i)) p := by
  have liftEnv {Γ Δ : Ctx} (s : Base) (r : Ren Γ Δ) (ρ : Env Δ) (x : Val s) :
      (fun {_} i => push ρ x (upRen s r i) : Env (s :: Γ)) =
      (fun {_} i => push (fun j => ρ (r j)) x i) := by
    funext t i
    cases i <;> rfl
  induction p generalizing Δ <;> simp only [ren, eval, *]

theorem eval_wk (p : Expr Γ k) (ρ : Env Γ) (x : Val s) :
    eval (push ρ x) (wk s p) = eval ρ p := eval_ren p _ _

theorem eval_sub (p : Expr Γ k) (σ : Sub Γ Δ) (ρ : Env Δ) :
    eval ρ (sub σ p) = eval (fun i => eval ρ (σ i)) p := by
  have liftEnv {Γ Δ : Ctx} (s : Base) (σ : Sub Γ Δ) (ρ : Env Δ) (x : Val s) :
      (fun {_} i => eval (push ρ x) (upSub s σ i) : Env (s :: Γ)) =
      (fun {_} i => push (fun j => eval ρ (σ j)) x i) := by
    funext t i
    cases i
    · rfl
    · exact eval_wk _ _ _
  induction p generalizing Δ <;> simp only [sub, eval, *]

theorem eval_at (p : Expr (s :: Γ) k) (a : Term Γ s) (ρ : Env Γ) :
    eval ρ (atTerm p a) = eval (push ρ (eval ρ a)) p := by
  have h : (fun {_} i => eval ρ (plug a i) : Env (s :: Γ)) = (fun {_} i => push ρ (eval ρ a) i) := by
    funext t i
    cases i <;> rfl
  rw [atTerm, eval_sub, h]

/-- Cancel a weakening against a substitution, including under binders. -/
theorem cancel (p : Expr Γ k) (r : Ren Γ Δ) (σ : Sub Δ Γ)
    (h : ∀ {s} (i : Var Γ s), σ (r i) = .var i) : sub σ (ren r p) = p := by
  have liftH {Γ Δ : Ctx} (r : Ren Γ Δ) (σ : Sub Δ Γ)
      (h : ∀ {s} (i : Var Γ s), σ (r i) = .var i)
      (t : Base) {s} (i : Var (t :: Γ) s) :
      upSub t σ (upRen t r i) = .var i := by
    cases i with
    | here => rfl
    | there i => simp only [upRen, upSub, h]; rfl
  induction p generalizing Δ with
  | var i => exact h i
  | all t p ih => exact congrArg (Expr.all t) (ih _ _ (liftH r σ h t))
  | name p ih => exact congrArg Expr.name (ih _ _ (liftH r σ h num))
  | zero | bot => rfl
  | succ _ ih => exact congrArg Expr.succ (ih r σ h)
  | add _ _ i j | mul _ _ i j | eq _ _ i j | meet _ _ i j | imp _ _ i j | mem _ _ i j =>
    simp only [ren, sub, i r σ h, j r σ h]

theorem at_wk (p : Expr Γ k) (a : Term Γ s) : atTerm (wk s p) a = p :=
  cancel p (fun i => .there i) (plug a) (fun _ => rfl)

theorem at_under {t : Base} (p : Expr (t :: Γ) k) (a : Term Γ s) :
    sub (upSub t (plug a)) (ren (upRen t (fun i => .there i)) p) = p :=
  cancel p _ _ (by intro u i; cases i <;> rfl)

theorem ren_ren {Θ : Ctx} (p : Expr Γ k) (f : Ren Δ Θ) (g : Ren Γ Δ) :
    ren f (ren g p) = ren (fun v => f (g v)) p := by
  have liftMap {Γ Δ Θ : Ctx} (f : Ren Δ Θ) (g : Ren Γ Δ) (s : Base) :
      (fun {_} v => (upRen s f) (upRen s g v) : Ren (s :: Γ) (s :: Θ)) =
      (fun {_} v => upRen s (fun v => f (g v)) v) := by
    funext t v
    cases v with
    | here => rfl
    | there v => rfl
  induction p generalizing Δ Θ <;> simp only [ren, *]

theorem sub_ren {Θ : Ctx} (p : Expr Γ k) (f : Sub Δ Θ) (g : Ren Γ Δ) :
    sub f (ren g p) = sub (fun v => f (g v)) p := by
  have liftMap {Γ Δ Θ : Ctx} (f : Sub Δ Θ) (g : Ren Γ Δ) (s : Base) :
      (fun {_} v => (upSub s f) (upRen s g v) : Sub (s :: Γ) (s :: Θ)) =
      (fun {_} v => upSub s (fun v => f (g v)) v) := by
    funext t v
    cases v with
    | here => rfl
    | there v => rfl
  induction p generalizing Δ Θ <;> simp only [ren, sub, *]

theorem ren_sub {Θ : Ctx} (p : Expr Γ k) (f : Ren Δ Θ) (g : Sub Γ Δ) :
    ren f (sub g p) = sub (fun v => ren f (g v)) p := by
  have liftMap {Γ Δ Θ : Ctx} (f : Ren Δ Θ) (g : Sub Γ Δ) (s : Base) :
      (fun {_} v => ren (upRen s f) (upSub s g v) : Sub (s :: Γ) (s :: Θ)) =
      (fun {_} v => upSub s (fun v => ren f (g v)) v) := by
    funext t v
    cases v with
    | here => rfl
    | there v => simp only [upSub, wk, ren_ren, upRen]
  induction p generalizing Δ Θ <;> simp only [ren, sub, *]

theorem sub_sub {Θ : Ctx} (p : Expr Γ k) (f : Sub Δ Θ) (g : Sub Γ Δ) :
    sub f (sub g p) = sub (fun v => sub f (g v)) p := by
  have liftMap {Γ Δ Θ : Ctx} (f : Sub Δ Θ) (g : Sub Γ Δ) (s : Base) :
      (fun {_} v => sub (upSub s f) (upSub s g v) : Sub (s :: Γ) (s :: Θ)) =
      (fun {_} v => upSub s (fun v => sub f (g v)) v) := by
    funext t v
    cases v with
    | here => rfl
    | there v => simp only [upSub, wk, sub_ren, ren_sub]
  induction p generalizing Δ Θ <;> simp only [sub, *]

end Hstar.Power
