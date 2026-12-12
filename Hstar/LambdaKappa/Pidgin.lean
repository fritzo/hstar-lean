module

public import Hstar.LambdaKappa.EagerDeterminism
import Mathlib.Data.Nat.Basic
import Mathlib.Order.RelClasses

/-!
# Pure Pidgin bracket abstraction and partial-application readback

This module formalizes the pure lambda-kappa-join fragment of Pomagma's Pidgin
representation (`pomagma/reducer/pidgin.{hpp,cpp}`):

- Scoped pure Pidgin syntax with combinators `I, K, B, C, W, S, J` and binary
  combinator constructors `COMP, TRAN, SUBS, JOIN`.
- Bottom-up bracket abstraction (`tryAbstract`, `abstract`, `convert`).
- `Value`-based partial-application readback (`eval`, `apply`, `saturate`,
  `reify`, `toTerm`), keeping combinators as partial applications until
  saturated, unfolding only when the final argument is a bare variable, and
  deferring all other applications to term construction.
- Denotational soundness with respect to `LambdaKappa.denote`.
- Exact 1:1 syntactic round-trip on eager-affine normal forms when every
  variable is copyable (in particular for `atomsOnly`), together with checked
  examples for binary joins under lambdas and the `cappedAffineCopy`
  counterexample when `w.varSucc > 0`.
-/

@[expose] public section

namespace Hstar.LambdaKappa

open Observation (Behavior)
open Observation.Behavior (bot_apply top_apply sup_app)

/-- Pure scoped Pidgin syntax for the lambda-kappa-join fragment. -/
inductive Pidgin : Nat → Type where
  | top {n : Nat} : Pidgin n
  | bot {n : Nat} : Pidgin n
  | I {n : Nat} : Pidgin n
  | K {n : Nat} : Pidgin n
  | B {n : Nat} : Pidgin n
  | C {n : Nat} : Pidgin n
  | W {n : Nat} : Pidgin n
  | S {n : Nat} : Pidgin n
  | J {n : Nat} : Pidgin n
  | var {n : Nat} : Fin n → Pidgin n
  | abs {n : Nat} : Pidgin (n + 1) → Pidgin n
  | app {n : Nat} : Pidgin n → Pidgin n → Pidgin n
  | comp {n : Nat} : Pidgin n → Pidgin n → Pidgin n
  | tran {n : Nat} : Pidgin n → Pidgin n → Pidgin n
  | subs {n : Nat} : Pidgin n → Pidgin n → Pidgin n
  | join {n : Nat} : Pidgin n → Pidgin n → Pidgin n
  deriving DecidableEq

namespace Pidgin

/-- Rename free de Bruijn variables in a Pidgin term. -/
def rename {n m : Nat} (ρ : Fin n → Fin m) : Pidgin n → Pidgin m
  | .top => .top
  | .bot => .bot
  | .I => .I
  | .K => .K
  | .B => .B
  | .C => .C
  | .W => .W
  | .S => .S
  | .J => .J
  | .var v => .var (ρ v)
  | .abs body => .abs (rename (liftRen ρ) body)
  | .app f a => .app (rename ρ f) (rename ρ a)
  | .comp f g => .comp (rename ρ f) (rename ρ g)
  | .tran f g => .tran (rename ρ f) (rename ρ g)
  | .subs f g => .subs (rename ρ f) (rename ρ g)
  | .join a b => .join (rename ρ a) (rename ρ b)

/-- Lift a Pidgin substitution under a binder. -/
def liftSub {n m : Nat} (σ : Fin n → Pidgin m) : Fin (n + 1) → Pidgin (m + 1) :=
  Fin.cases (.var 0) (fun v => (σ v).rename Fin.succ)

/-- Capture-avoiding substitution on Pidgin terms. -/
def subst {n m : Nat} (σ : Fin n → Pidgin m) : Pidgin n → Pidgin m
  | .top => .top
  | .bot => .bot
  | .I => .I
  | .K => .K
  | .B => .B
  | .C => .C
  | .W => .W
  | .S => .S
  | .J => .J
  | .var v => σ v
  | .abs body => .abs (subst (liftSub σ) body)
  | .app f a => .app (subst σ f) (subst σ a)
  | .comp f g => .comp (subst σ f) (subst σ g)
  | .tran f g => .tran (subst σ f) (subst σ g)
  | .subs f g => .subs (subst σ f) (subst σ g)
  | .join a b => .join (subst σ a) (subst σ b)

/-- Drop the newest de Bruijn index (unshift), used when variable `0` is unused. -/
def dropZero {n : Nat} (p : Pidgin (n + 1)) : Pidgin n :=
  p.subst (Fin.cases .bot .var)

/-- Count syntactic occurrences of variable `v` in a Pidgin term. -/
def varCount {n : Nat} : Fin n → Pidgin n → Nat
  | v, .var w => if v = w then 1 else 0
  | _, .top | _, .bot | _, .I | _, .K | _, .B | _, .C | _, .W | _, .S | _, .J => 0
  | v, .abs body => varCount v.succ body
  | v, .app f a => varCount v f + varCount v a
  | v, .comp f g => varCount v f + varCount v g
  | v, .tran f g => varCount v f + varCount v g
  | v, .subs f g => varCount v f + varCount v g
  | v, .join a b => varCount v a + varCount v b

/-- A Pidgin term contains no `abs` constructors. -/
def absFree {n : Nat} : Pidgin n → Prop
  | .abs _ => False
  | .app f a | .comp f a | .tran f a | .subs f a | .join f a => absFree f ∧ absFree a
  | .top | .bot | .I | .K | .B | .C | .W | .S | .J | .var _ => True

/-- A Pidgin term contains no `join` constructors. -/
def joinFree {n : Nat} : Pidgin n → Prop
  | .join .. => False
  | .abs body => joinFree body
  | .app f a | .comp f a | .tran f a | .subs f a => joinFree f ∧ joinFree a
  | .top | .bot | .I | .K | .B | .C | .W | .S | .J | .var _ => True

theorem rename_dropZero_of_varCount_zero {n : Nat} :
    ∀ {p : Pidgin (n + 1)}, absFree p → varCount 0 p = 0 →
      p.dropZero.rename Fin.succ = p
  | .top, _, _ | .bot, _, _ | .I, _, _ | .K, _, _ | .B, _, _ | .C, _, _
  | .W, _, _ | .S, _, _ | .J, _, _ => rfl
  | .var v, _, hv => by
    revert hv
    refine Fin.cases ?_ (fun _ _ => rfl) v
    intro hv
    simp [varCount] at hv
  | .abs _, ha, _ => ha.elim
  | .app f a, ha, hv => by
    simp only [varCount, Nat.add_eq_zero_iff] at hv
    exact congrArg₂ Pidgin.app (rename_dropZero_of_varCount_zero ha.1 hv.1)
      (rename_dropZero_of_varCount_zero ha.2 hv.2)
  | .comp f g, ha, hv => by
    simp only [varCount, Nat.add_eq_zero_iff] at hv
    exact congrArg₂ Pidgin.comp (rename_dropZero_of_varCount_zero ha.1 hv.1)
      (rename_dropZero_of_varCount_zero ha.2 hv.2)
  | .tran f g, ha, hv => by
    simp only [varCount, Nat.add_eq_zero_iff] at hv
    exact congrArg₂ Pidgin.tran (rename_dropZero_of_varCount_zero ha.1 hv.1)
      (rename_dropZero_of_varCount_zero ha.2 hv.2)
  | .subs f g, ha, hv => by
    simp only [varCount, Nat.add_eq_zero_iff] at hv
    exact congrArg₂ Pidgin.subs (rename_dropZero_of_varCount_zero ha.1 hv.1)
      (rename_dropZero_of_varCount_zero ha.2 hv.2)
  | .join a b, ha, hv => by
    simp only [varCount, Nat.add_eq_zero_iff] at hv
    exact congrArg₂ Pidgin.join (rename_dropZero_of_varCount_zero ha.1 hv.1)
      (rename_dropZero_of_varCount_zero ha.2 hv.2)

theorem absFree_dropZero {n : Nat} :
    ∀ {p : Pidgin (n + 1)}, absFree p → absFree p.dropZero
  | .top, _ | .bot, _ | .I, _ | .K, _ | .B, _ | .C, _ | .W, _ | .S, _ | .J, _ => trivial
  | .var v, _ => Fin.cases trivial (fun _ => trivial) v
  | .abs _, ha => ha.elim
  | .app _ _, ha | .comp _ _, ha | .tran _ _, ha | .subs _ _, ha | .join _ _, ha =>
    ⟨absFree_dropZero ha.1, absFree_dropZero ha.2⟩

theorem joinFree_dropZero {n : Nat} :
    ∀ {p : Pidgin (n + 1)}, absFree p → joinFree p → joinFree p.dropZero
  | .top, _, _ | .bot, _, _ | .I, _, _ | .K, _, _ | .B, _, _ | .C, _, _
  | .W, _, _ | .S, _, _ | .J, _, _ => trivial
  | .var v, _, _ => Fin.cases trivial (fun _ => trivial) v
  | .abs _, ha, _ => ha.elim
  | .join _ _, _, hj => hj.elim
  | .app _ _, ha, hj | .comp _ _, ha, hj | .tran _ _, ha, hj | .subs _ _, ha, hj =>
    ⟨joinFree_dropZero ha.1 hj.1, joinFree_dropZero ha.2 hj.2⟩

theorem varCount_dropZero {n : Nat} :
    ∀ {p : Pidgin (n + 1)}, absFree p → (v : Fin n) →
      varCount v p.dropZero = varCount v.succ p
  | .top, _, _ | .bot, _, _ | .I, _, _ | .K, _, _ | .B, _, _ | .C, _, _
  | .W, _, _ | .S, _, _ | .J, _, _ => rfl
  | .var w, _, v => by
    refine Fin.cases ?_ (fun i => ?_) w
    · simp [dropZero, subst, varCount, Fin.succ_ne_zero]
    · simp [dropZero, subst, varCount, Fin.succ_inj]
  | .abs _, ha, _ => ha.elim
  | .app f a, ha, v => by
    change varCount v f.dropZero + varCount v a.dropZero = varCount v.succ f + varCount v.succ a
    rw [varCount_dropZero ha.1 v, varCount_dropZero ha.2 v]
  | .comp f g, ha, v => by
    change varCount v f.dropZero + varCount v g.dropZero = varCount v.succ f + varCount v.succ g
    rw [varCount_dropZero ha.1 v, varCount_dropZero ha.2 v]
  | .tran f g, ha, v => by
    change varCount v f.dropZero + varCount v g.dropZero = varCount v.succ f + varCount v.succ g
    rw [varCount_dropZero ha.1 v, varCount_dropZero ha.2 v]
  | .subs f g, ha, v => by
    change varCount v f.dropZero + varCount v g.dropZero = varCount v.succ f + varCount v.succ g
    rw [varCount_dropZero ha.1 v, varCount_dropZero ha.2 v]
  | .join a b, ha, v => by
    change varCount v a.dropZero + varCount v b.dropZero = varCount v.succ a + varCount v.succ b
    rw [varCount_dropZero ha.1 v, varCount_dropZero ha.2 v]

end Pidgin

/-- Translate scoped `LambdaKappa` syntax into pure Pidgin syntax. -/
def toPidgin {n : Nat} : LambdaKappa n → Pidgin n
  | .var v => .var v
  | .bot => .bot
  | .top => .top
  | .kon body => .app .K (toPidgin body)
  | .lam body => .abs (toPidgin body)
  | .app f a => .app (toPidgin f) (toPidgin a)
  | .join a b => .join (toPidgin a) (toPidgin b)

/-- Compose a combinator `c` with `f`, omitting `I` when `f = .I`. -/
def compOpt {n : Nat} (c : Pidgin n) : Pidgin n → Pidgin n
  | .I => c
  | f => .comp c f

/-- Bracket abstraction of variable `0` from an `abs`-free Pidgin term,
returning `none` when variable `0` does not occur. Mirrors
`PidginStore::try_abstract` in `pomagma/reducer/pidgin.cpp`. -/
def tryAbstract {n : Nat} : Pidgin (n + 1) → Option (Pidgin n)
  | .var v => if v = 0 then some .I else none
  | .app lhs rhs =>
    match tryAbstract lhs, tryAbstract rhs with
    | some la, some .I => some (.app .W la)
    | some la, some ra => some (.subs la ra)
    | some la, none => some (.tran la rhs.dropZero)
    | none, some .I => some lhs.dropZero
    | none, some ra => some (.comp lhs.dropZero ra)
    | none, none => none
  | .comp lhs rhs =>
    match tryAbstract lhs, tryAbstract rhs with
    | some la, some .I => some (.app .W (compOpt .B la))
    | some la, some ra => some (.subs (compOpt .B la) ra)
    | some la, none => some (.tran (compOpt .B la) rhs.dropZero)
    | none, some .I => some (.app .B lhs.dropZero)
    | none, some ra => some (.comp (.app .B lhs.dropZero) ra)
    | none, none => none
  | .tran lhs rhs =>
    match tryAbstract lhs, tryAbstract rhs with
    | some la, some .I => some (.app .W (compOpt .C la))
    | some la, some ra => some (.subs (compOpt .C la) ra)
    | some la, none => some (.tran (compOpt .C la) rhs.dropZero)
    | none, some .I => some (.app .C lhs.dropZero)
    | none, some ra => some (.comp (.app .C lhs.dropZero) ra)
    | none, none => none
  | .subs lhs rhs =>
    match tryAbstract lhs, tryAbstract rhs with
    | some la, some .I => some (.app .W (compOpt .S la))
    | some la, some ra => some (.subs (compOpt .S la) ra)
    | some la, none => some (.tran (compOpt .S la) rhs.dropZero)
    | none, some .I => some (.app .S lhs.dropZero)
    | none, some ra => some (.comp (.app .S lhs.dropZero) ra)
    | none, none => none
  | .join lhs rhs =>
    match tryAbstract lhs, tryAbstract rhs with
    | some la, some ra =>
      if la = .I then
        if ra = .I then some .I else some (.subs .J ra)
      else if ra = .I then some (.subs .J la)
      else some (.join la ra)
    | some la, none =>
      if la = .I then some (.app .J rhs.dropZero)
      else some (.comp (.app .J rhs.dropZero) la)
    | none, some ra =>
      if ra = .I then some (.app .J lhs.dropZero)
      else some (.comp (.app .J lhs.dropZero) ra)
    | none, none => none
  | .top | .bot | .I | .K | .B | .C | .W | .S | .J | .abs _ => none

/-- Abstract variable `0` from an `abs`-free Pidgin term. Mirrors
`PidginStore::abstract`. -/
def abstract {n : Nat} (body : Pidgin (n + 1)) : Pidgin n :=
  match tryAbstract body with
  | some q => q
  | none =>
    match body with
    | .top => .top
    | .bot => .bot
    | _ => .app .K body.dropZero

/-- Eliminate all `abs` nodes bottom-up via `abstract`. Mirrors
`PidginStore::convert`. -/
def convert {n : Nat} : Pidgin n → Pidgin n
  | .abs body => abstract (convert body)
  | .app lhs rhs => .app (convert lhs) (convert rhs)
  | .comp lhs rhs => .comp (convert lhs) (convert rhs)
  | .tran lhs rhs => .tran (convert lhs) (convert rhs)
  | .subs lhs rhs => .subs (convert lhs) (convert rhs)
  | .join lhs rhs => .join (convert lhs) (convert rhs)
  | p => p

/-! ### Value-based partial-application readback -/

/-- Partial-application values used by `PidginStore::eval` / `apply` / `reify`. -/
inductive Value : Nat → Type where
  | term {n : Nat} : LambdaKappa n → Value n
  | combI {n : Nat} : Value n
  | combK0 {n : Nat} : Value n
  | combK1 {n : Nat} : Value n → Value n
  | combB0 {n : Nat} : Value n
  | combB1 {n : Nat} : Value n → Value n
  | combB2 {n : Nat} : Value n → Value n → Value n
  | combC0 {n : Nat} : Value n
  | combC1 {n : Nat} : Value n → Value n
  | combC2 {n : Nat} : Value n → Value n → Value n
  | combW0 {n : Nat} : Value n
  | combW1 {n : Nat} : Value n → Value n
  | combS0 {n : Nat} : Value n
  | combS1 {n : Nat} : Value n → Value n
  | combS2 {n : Nat} : Value n → Value n → Value n
  | combJ0 {n : Nat} : Value n
  | combJ1 {n : Nat} : Value n → Value n

namespace Value

/-- Number of suspended combinator heads in a `Value`, used as the termination
measure for `apply` and `reify`. -/
def combWeight {n : Nat} : Value n → Nat
  | .term _ => 0
  | .combI | .combK0 | .combB0 | .combC0 | .combW0 | .combS0 | .combJ0 => 1
  | .combK1 x | .combB1 x | .combC1 x | .combW1 x | .combS1 x | .combJ1 x => 1 + x.combWeight
  | .combB2 x y | .combC2 x y | .combS2 x y => 1 + x.combWeight + y.combWeight

/-- Number of missing arguments until a combinator value is saturated. -/
def missing {n : Nat} : Value n → Nat
  | .term _ => 0
  | .combI | .combK1 _ | .combB2 _ _ | .combC2 _ _ | .combW1 _ | .combS2 _ _ | .combJ1 _ => 1
  | .combK0 | .combB1 _ | .combC1 _ | .combW0 | .combS1 _ | .combJ0 => 2
  | .combB0 | .combC0 | .combS0 => 3

/-- Rename free variables inside a `Value`. -/
def rename {n m : Nat} (ρ : Fin n → Fin m) : Value n → Value m
  | .term t => .term (t.rename ρ)
  | .combI => .combI
  | .combK0 => .combK0
  | .combK1 x => .combK1 (x.rename ρ)
  | .combB0 => .combB0
  | .combB1 x => .combB1 (x.rename ρ)
  | .combB2 x y => .combB2 (x.rename ρ) (y.rename ρ)
  | .combC0 => .combC0
  | .combC1 x => .combC1 (x.rename ρ)
  | .combC2 x y => .combC2 (x.rename ρ) (y.rename ρ)
  | .combW0 => .combW0
  | .combW1 x => .combW1 (x.rename ρ)
  | .combS0 => .combS0
  | .combS1 x => .combS1 (x.rename ρ)
  | .combS2 x y => .combS2 (x.rename ρ) (y.rename ρ)
  | .combJ0 => .combJ0
  | .combJ1 x => .combJ1 (x.rename ρ)

@[simp] theorem combWeight_rename {n m : Nat} (ρ : Fin n → Fin m) (v : Value n) :
    (v.rename ρ).combWeight = v.combWeight := by
  induction v with
  | term | combI | combK0 | combB0 | combC0 | combW0 | combS0 | combJ0 => rfl
  | combK1 _ ih | combB1 _ ih | combC1 _ ih | combW1 _ ih | combS1 _ ih | combJ1 _ ih =>
    simp [rename, combWeight, ih]
  | combB2 _ _ ihx ihy | combC2 _ _ ihx ihy | combS2 _ _ ihx ihy =>
    simp [rename, combWeight, ihx, ihy]

@[simp] theorem missing_rename {n m : Nat} (ρ : Fin n → Fin m) (v : Value n) :
    (v.rename ρ).missing = v.missing := by
  cases v <;> rfl

theorem rename_comp {n m k : Nat} (ρ₁ : Fin n → Fin m) (ρ₂ : Fin m → Fin k) (v : Value n) :
    (v.rename ρ₁).rename ρ₂ = v.rename (ρ₂ ∘ ρ₁) := by
  have hlk : ∀ {n m k : Nat} (ρ₁ : Fin n → Fin m) (ρ₂ : Fin m → Fin k) (t : LambdaKappa n),
      (t.rename ρ₁).rename ρ₂ = t.rename (ρ₂ ∘ ρ₁) := by
    intro n m k ρ₁ ρ₂ t
    induction t generalizing m k with
    | var | bot | top => rfl
    | app f x ihf ihx => simp only [LambdaKappa.rename, ihf, ihx]
    | join a b iha ihb => simp only [LambdaKappa.rename, iha, ihb]
    | kon b ih => simp only [LambdaKappa.rename, ih]
    | lam b ih =>
      simp only [LambdaKappa.rename, ih]
      congr 2
      funext i
      refine Fin.cases rfl (fun _ => rfl) i
  induction v with
  | term t => exact congrArg Value.term (hlk ρ₁ ρ₂ t)
  | combI | combK0 | combB0 | combC0 | combW0 | combS0 | combJ0 => rfl
  | combK1 _ ih | combB1 _ ih | combC1 _ ih | combW1 _ ih | combS1 _ ih | combJ1 _ ih =>
    simp only [rename, ih]
  | combB2 _ _ ihx ihy | combC2 _ _ ihx ihy | combS2 _ _ ihx ihy =>
    simp only [rename, ihx, ihy]

/-- Extract the variable index if a `Value` is a bare `.term (.var v)`. -/
def asVar? {n : Nat} : Value n → Option (Fin n)
  | .term (.var v) => some v
  | _ => none

@[simp] theorem asVar?_rename {n m : Nat} (ρ : Fin n → Fin m) (v : Value n) :
    (v.rename ρ).asVar? = v.asVar?.map ρ := by
  cases v with
  | term t => cases t <;> rfl
  | _ => rfl

theorem eq_term_var_of_asVar?_eq_some {n : Nat} {a : Value n} {v : Fin n}
    (h : a.asVar? = some v) : a = .term (.var v) := by
  cases a with
  | term t =>
    cases t with
    | var w => cases h; rfl
    | _ => cases h
  | _ => cases h

end Value

/-- Saturated combinator calls for `saturate`. -/
inductive Saturated (n : Nat) : Type where
  | i (x : Value n)
  | k (x y : Value n)
  | b (x y z : Value n)
  | c (x y z : Value n)
  | w (x y : Value n)
  | s (x y z : Value n)
  | j (x y : Value n)

mutual
  /-- Mutual helper for `apply` carrying its `combWeight` bound. -/
  def applyCore {n : Nat} (f a : Value n) :
      { r : Value n // r.combWeight ≤ f.combWeight + a.combWeight } :=
    match f with
    | .term t => ⟨.term (.app t (reifyCore a)), by simp [Value.combWeight]⟩
    | .combK0 => ⟨.combK1 a, by simp [Value.combWeight]⟩
    | .combB0 => ⟨.combB1 a, by simp [Value.combWeight]⟩
    | .combB1 x => ⟨.combB2 x a, by simp [Value.combWeight]⟩
    | .combC0 => ⟨.combC1 a, by simp [Value.combWeight]⟩
    | .combC1 x => ⟨.combC2 x a, by simp [Value.combWeight]⟩
    | .combW0 => ⟨.combW1 a, by simp [Value.combWeight]⟩
    | .combS0 => ⟨.combS1 a, by simp [Value.combWeight]⟩
    | .combS1 x => ⟨.combS2 x a, by simp [Value.combWeight]⟩
    | .combJ0 => ⟨.combJ1 a, by simp [Value.combWeight]⟩
    | .combI =>
      match a.asVar? with
      | some v => ⟨.term (.var v), by simp [Value.combWeight]⟩
      | none => ⟨.term (.app (reifyCore .combI) (reifyCore a)), by simp [Value.combWeight]⟩
    | .combK1 x =>
      match a.asVar? with
      | some _ => ⟨x, by simp [Value.combWeight]; omega⟩
      | none => ⟨.term (.app (reifyCore (.combK1 x)) (reifyCore a)), by simp [Value.combWeight]⟩
    | .combB2 x y =>
      match a.asVar? with
      | some v =>
        let ⟨r1, hr1⟩ := applyCore y (.term (.var v))
        let ⟨r2, hr2⟩ := applyCore x r1
        ⟨r2, by simp [Value.combWeight] at hr1 ⊢; omega⟩
      | none => ⟨.term (.app (reifyCore (.combB2 x y)) (reifyCore a)), by simp [Value.combWeight]⟩
    | .combC2 x y =>
      match a.asVar? with
      | some v =>
        let ⟨r1, hr1⟩ := applyCore x (.term (.var v))
        let ⟨r2, hr2⟩ := applyCore r1 y
        ⟨r2, by simp [Value.combWeight] at hr1 ⊢; omega⟩
      | none => ⟨.term (.app (reifyCore (.combC2 x y)) (reifyCore a)), by simp [Value.combWeight]⟩
    | .combW1 x =>
      match a.asVar? with
      | some v =>
        let ⟨r1, hr1⟩ := applyCore x (.term (.var v))
        let ⟨r2, hr2⟩ := applyCore r1 (.term (.var v))
        ⟨r2, by simp [Value.combWeight] at hr1 hr2 ⊢; omega⟩
      | none => ⟨.term (.app (reifyCore (.combW1 x)) (reifyCore a)), by simp [Value.combWeight]⟩
    | .combS2 x y =>
      match a.asVar? with
      | some v =>
        let ⟨r1, hr1⟩ := applyCore x (.term (.var v))
        let ⟨r2, hr2⟩ := applyCore y (.term (.var v))
        let ⟨r3, hr3⟩ := applyCore r1 r2
        ⟨r3, by simp [Value.combWeight] at hr1 hr2 ⊢; omega⟩
      | none => ⟨.term (.app (reifyCore (.combS2 x y)) (reifyCore a)), by simp [Value.combWeight]⟩
    | .combJ1 x =>
      match a.asVar? with
      | some v =>
        ⟨.term (joinConstants (reifyCore x) (.var v)), by simp [Value.combWeight]⟩
      | none => ⟨.term (.app (reifyCore (.combJ1 x)) (reifyCore a)), by simp [Value.combWeight]⟩
  termination_by 2 * (f.combWeight + a.combWeight) + 1
  decreasing_by all_goals (simp_wf; simp [Value.combWeight] at *; try omega)

  /-- Mutual helper for `reify`. -/
  def reifyCore {n : Nat} (v : Value n) : LambdaKappa n :=
    match v with
    | .term t => t
    | .combI => eagerLam (.var 0)
    | .combK0 => eagerLam (eagerLam (.var 1))
    | .combK1 x => eagerLam (reifyCore (x.rename Fin.succ))
    | .combB0 =>
      let ⟨r1, _⟩ := applyCore (.term (.var 1) : Value (n + 3)) (.term (.var 0))
      let ⟨r2, _⟩ := applyCore (.term (.var 2) : Value (n + 3)) r1
      eagerLam (eagerLam (eagerLam (reifyCore r2)))
    | .combB1 x =>
      let ⟨r1, _⟩ := applyCore (.term (.var 1) : Value (n + 2)) (.term (.var 0))
      let ⟨r2, _⟩ := applyCore (x.rename (Fin.succ ∘ Fin.succ)) r1
      eagerLam (eagerLam (reifyCore r2))
    | .combB2 x y =>
      let ⟨r1, _⟩ := applyCore (y.rename Fin.succ) (.term (.var 0))
      let ⟨r2, _⟩ := applyCore (x.rename Fin.succ) r1
      eagerLam (reifyCore r2)
    | .combC0 =>
      let ⟨r1, _⟩ := applyCore (.term (.var 2) : Value (n + 3)) (.term (.var 0))
      let ⟨r2, _⟩ := applyCore r1 (.term (.var 1))
      eagerLam (eagerLam (eagerLam (reifyCore r2)))
    | .combC1 x =>
      let ⟨r1, _⟩ := applyCore (x.rename (Fin.succ ∘ Fin.succ)) (.term (.var 0))
      let ⟨r2, _⟩ := applyCore r1 (.term (.var 1))
      eagerLam (eagerLam (reifyCore r2))
    | .combC2 x y =>
      let ⟨r1, _⟩ := applyCore (x.rename Fin.succ) (.term (.var 0))
      let ⟨r2, _⟩ := applyCore r1 (y.rename Fin.succ)
      eagerLam (reifyCore r2)
    | .combW0 =>
      let ⟨r1, _⟩ := applyCore (.term (.var 1) : Value (n + 2)) (.term (.var 0))
      let ⟨r2, _⟩ := applyCore r1 (.term (.var 0))
      eagerLam (eagerLam (reifyCore r2))
    | .combW1 x =>
      let ⟨r1, _⟩ := applyCore (x.rename Fin.succ) (.term (.var 0))
      let ⟨r2, _⟩ := applyCore r1 (.term (.var 0))
      eagerLam (reifyCore r2)
    | .combS0 =>
      let ⟨r1, _⟩ := applyCore (.term (.var 2) : Value (n + 3)) (.term (.var 0))
      let ⟨r2, _⟩ := applyCore (.term (.var 1) : Value (n + 3)) (.term (.var 0))
      let ⟨r3, _⟩ := applyCore r1 r2
      eagerLam (eagerLam (eagerLam (reifyCore r3)))
    | .combS1 x =>
      let ⟨r1, _⟩ := applyCore (x.rename (Fin.succ ∘ Fin.succ)) (.term (.var 0))
      let ⟨r2, _⟩ := applyCore (.term (.var 1) : Value (n + 2)) (.term (.var 0))
      let ⟨r3, _⟩ := applyCore r1 r2
      eagerLam (eagerLam (reifyCore r3))
    | .combS2 x y =>
      let ⟨r1, _⟩ := applyCore (x.rename Fin.succ) (.term (.var 0))
      let ⟨r2, _⟩ := applyCore (y.rename Fin.succ) (.term (.var 0))
      let ⟨r3, _⟩ := applyCore r1 r2
      eagerLam (reifyCore r3)
    | .combJ0 =>
      eagerLam (eagerLam (joinConstants (.var 1) (.var 0)))
    | .combJ1 x =>
      eagerLam (joinConstants (reifyCore (x.rename Fin.succ)) (.var 0))
  termination_by 2 * v.combWeight
  decreasing_by all_goals (simp_wf; simp [Value.combWeight] at *; try omega)
end

/-- Apply a `Value` to an argument, accumulating partial combinators and
unfolding saturated combinators only on bare variables. Mirrors
`PidginStore::apply`. -/
def apply {n : Nat} (f a : Value n) : Value n := (applyCore f a).val

/-- Reify a `Value` to a `LambdaKappa` term by eta-expanding unsaturated
combinators with fresh variables. Mirrors `PidginStore::reify`. -/
def reify {n : Nat} (v : Value n) : LambdaKappa n := reifyCore v

/-- Unfold a saturated combinator call. Mirrors `PidginStore::saturate`. -/
def saturate {n : Nat} : Saturated n → Value n
  | .i x => x
  | .k x _ => x
  | .b x y z => apply x (apply y z)
  | .c x y z => apply (apply x z) y
  | .w x y => apply (apply x y) y
  | .s x y z => apply (apply x z) (apply y z)
  | .j x y => .term (joinConstants (reify x) (reify y))

theorem combWeight_apply_le {n : Nat} (f a : Value n) :
    (apply f a).combWeight ≤ f.combWeight + a.combWeight :=
  (applyCore f a).property

/-! ### Equation lemmas for `apply` and `reify` -/

@[simp] theorem apply_term {n : Nat} (t : LambdaKappa n) (a : Value n) :
    apply (.term t) a = .term (.app t (reify a)) := by
  rw [apply, applyCore.eq_def]; rfl

@[simp] theorem apply_combK0 {n : Nat} (a : Value n) : apply .combK0 a = .combK1 a := by
  rw [apply, applyCore.eq_def]
@[simp] theorem apply_combB0 {n : Nat} (a : Value n) : apply .combB0 a = .combB1 a := by
  rw [apply, applyCore.eq_def]
@[simp] theorem apply_combB1 {n : Nat} (x a : Value n) : apply (.combB1 x) a = .combB2 x a := by
  rw [apply, applyCore.eq_def]
@[simp] theorem apply_combC0 {n : Nat} (a : Value n) : apply .combC0 a = .combC1 a := by
  rw [apply, applyCore.eq_def]
@[simp] theorem apply_combC1 {n : Nat} (x a : Value n) : apply (.combC1 x) a = .combC2 x a := by
  rw [apply, applyCore.eq_def]
@[simp] theorem apply_combW0 {n : Nat} (a : Value n) : apply .combW0 a = .combW1 a := by
  rw [apply, applyCore.eq_def]
@[simp] theorem apply_combS0 {n : Nat} (a : Value n) : apply .combS0 a = .combS1 a := by
  rw [apply, applyCore.eq_def]
@[simp] theorem apply_combS1 {n : Nat} (x a : Value n) : apply (.combS1 x) a = .combS2 x a := by
  rw [apply, applyCore.eq_def]
@[simp] theorem apply_combJ0 {n : Nat} (a : Value n) : apply .combJ0 a = .combJ1 a := by
  rw [apply, applyCore.eq_def]

@[simp] theorem apply_combI_var {n : Nat} (v : Fin n) :
    apply .combI (.term (.var v)) = .term (.var v) := by
  rw [apply, applyCore.eq_def]; rfl

@[simp] theorem apply_combK1_var {n : Nat} (x : Value n) (v : Fin n) :
    apply (.combK1 x) (.term (.var v)) = x := by
  rw [apply, applyCore.eq_def]; rfl

@[simp] theorem apply_combB2_var {n : Nat} (x y : Value n) (v : Fin n) :
    apply (.combB2 x y) (.term (.var v)) = apply x (apply y (.term (.var v))) := by
  rw [apply, applyCore.eq_def]; rfl

@[simp] theorem apply_combC2_var {n : Nat} (x y : Value n) (v : Fin n) :
    apply (.combC2 x y) (.term (.var v)) = apply (apply x (.term (.var v))) y := by
  rw [apply, applyCore.eq_def]; rfl

@[simp] theorem apply_combW1_var {n : Nat} (x : Value n) (v : Fin n) :
    apply (.combW1 x) (.term (.var v)) = apply (apply x (.term (.var v))) (.term (.var v)) := by
  rw [apply, applyCore.eq_def]; rfl

@[simp] theorem apply_combS2_var {n : Nat} (x y : Value n) (v : Fin n) :
    apply (.combS2 x y) (.term (.var v)) =
      apply (apply x (.term (.var v))) (apply y (.term (.var v))) := by
  rw [apply, applyCore.eq_def]; rfl

@[simp] theorem apply_combJ1_var {n : Nat} (x : Value n) (v : Fin n) :
    apply (.combJ1 x) (.term (.var v)) = .term (joinConstants (reify x) (.var v)) := by
  rw [apply, applyCore.eq_def]; rfl

theorem apply_of_missing_one_nonvar {n : Nat} {f a : Value n}
    (hm : f.missing = 1) (ha : a.asVar? = none) :
    apply f a = .term (.app (reify f) (reify a)) := by
  cases f with
  | combI | combK1 _ | combB2 _ _ | combC2 _ _ | combW1 _ | combS2 _ _ | combJ1 _ =>
    rw [apply, applyCore.eq_def]
    simp [ha, reify]
  | _ => cases hm

@[simp] theorem reify_term {n : Nat} (t : LambdaKappa n) : reify (.term t) = t := by
  rw [reify, reifyCore.eq_def]
@[simp] theorem reify_combI {n : Nat} : reify (.combI : Value n) = eagerLam (.var 0) := by
  rw [reify, reifyCore.eq_def]
@[simp] theorem reify_combK0 {n : Nat} :
    reify (.combK0 : Value n) = eagerLam (eagerLam (.var 1)) := by
  rw [reify, reifyCore.eq_def]
@[simp] theorem reify_combK1 {n : Nat} (x : Value n) :
    reify (.combK1 x) = eagerLam (reify (x.rename Fin.succ)) := by
  rw [reify, reifyCore.eq_def]; rfl
@[simp] theorem reify_combB0 {n : Nat} :
    reify (.combB0 : Value n) =
      eagerLam (eagerLam (eagerLam
        (reify (apply (.term (.var 2) : Value (n + 3))
          (apply (.term (.var 1) : Value (n + 3)) (.term (.var 0))))))) := by
  rw [reify, reifyCore.eq_def]; rfl
@[simp] theorem reify_combB1 {n : Nat} (x : Value n) :
    reify (.combB1 x) =
      eagerLam (eagerLam (reify (apply (x.rename (Fin.succ ∘ Fin.succ))
        (apply (.term (.var 1) : Value (n + 2)) (.term (.var 0)))))) := by
  rw [reify, reifyCore.eq_def]; rfl
@[simp] theorem reify_combB2 {n : Nat} (x y : Value n) :
    reify (.combB2 x y) =
      eagerLam (reify (apply (x.rename Fin.succ) (apply (y.rename Fin.succ) (.term (.var 0))))) := by
  rw [reify, reifyCore.eq_def]; rfl
@[simp] theorem reify_combC0 {n : Nat} :
    reify (.combC0 : Value n) =
      eagerLam (eagerLam (eagerLam
        (reify (apply (apply (.term (.var 2) : Value (n + 3)) (.term (.var 0)))
          (.term (.var 1)))))) := by
  rw [reify, reifyCore.eq_def]; rfl
@[simp] theorem reify_combC1 {n : Nat} (x : Value n) :
    reify (.combC1 x) =
      eagerLam (eagerLam (reify (apply (apply (x.rename (Fin.succ ∘ Fin.succ)) (.term (.var 0)))
        (.term (.var 1))))) := by
  rw [reify, reifyCore.eq_def]; rfl
@[simp] theorem reify_combC2 {n : Nat} (x y : Value n) :
    reify (.combC2 x y) =
      eagerLam (reify (apply (apply (x.rename Fin.succ) (.term (.var 0))) (y.rename Fin.succ))) := by
  rw [reify, reifyCore.eq_def]; rfl
@[simp] theorem reify_combW0 {n : Nat} :
    reify (.combW0 : Value n) =
      eagerLam (eagerLam
        (reify (apply (apply (.term (.var 1) : Value (n + 2)) (.term (.var 0)))
          (.term (.var 0))))) := by
  rw [reify, reifyCore.eq_def]; rfl
@[simp] theorem reify_combW1 {n : Nat} (x : Value n) :
    reify (.combW1 x) =
      eagerLam (reify (apply (apply (x.rename Fin.succ) (.term (.var 0))) (.term (.var 0)))) := by
  rw [reify, reifyCore.eq_def]; rfl
@[simp] theorem reify_combS0 {n : Nat} :
    reify (.combS0 : Value n) =
      eagerLam (eagerLam (eagerLam
        (reify (apply (apply (.term (.var 2) : Value (n + 3)) (.term (.var 0)))
          (apply (.term (.var 1) : Value (n + 3)) (.term (.var 0))))))) := by
  rw [reify, reifyCore.eq_def]; rfl
@[simp] theorem reify_combS1 {n : Nat} (x : Value n) :
    reify (.combS1 x) =
      eagerLam (eagerLam (reify (apply (apply (x.rename (Fin.succ ∘ Fin.succ)) (.term (.var 0)))
        (apply (.term (.var 1) : Value (n + 2)) (.term (.var 0)))))) := by
  rw [reify, reifyCore.eq_def]; rfl
@[simp] theorem reify_combS2 {n : Nat} (x y : Value n) :
    reify (.combS2 x y) =
      eagerLam (reify (apply (apply (x.rename Fin.succ) (.term (.var 0)))
        (apply (y.rename Fin.succ) (.term (.var 0))))) := by
  rw [reify, reifyCore.eq_def]; rfl
@[simp] theorem reify_combJ0 {n : Nat} :
    reify (.combJ0 : Value n) = eagerLam (eagerLam (joinConstants (.var 1) (.var 0))) := by
  rw [reify, reifyCore.eq_def]
@[simp] theorem reify_combJ1 {n : Nat} (x : Value n) :
    reify (.combJ1 x) = eagerLam (joinConstants (reify (x.rename Fin.succ)) (.var 0)) := by
  rw [reify, reifyCore.eq_def]; rfl

/-- Evaluate a pure Pidgin term to a partial-application `Value`. Mirrors
`PidginStore::eval_impl`. -/
def eval {n : Nat} : Pidgin n → Value n
  | .var v => .term (.var v)
  | .top => .term .top
  | .bot => .term .bot
  | .I => .combI
  | .K => .combK0
  | .B => .combB0
  | .C => .combC0
  | .W => .combW0
  | .S => .combS0
  | .J => .combJ0
  | .abs body => .term (eagerLam (reify (eval body)))
  | .app lhs rhs => apply (eval lhs) (eval rhs)
  | .comp lhs rhs => .combB2 (eval lhs) (eval rhs)
  | .tran lhs rhs => .combC2 (eval lhs) (eval rhs)
  | .subs lhs rhs => .combS2 (eval lhs) (eval rhs)
  | .join lhs rhs => .term (joinConstants (reify (eval lhs)) (reify (eval rhs)))

/-- Read back a pure Pidgin term into `LambdaKappa`. Mirrors
`PidginStore::to_term`. -/
def toTerm {n : Nat} (p : Pidgin n) : LambdaKappa n :=
  reify (eval p)

/-! ### Renaming commutativity and `reify` eta-expansion -/

private theorem varCount_rename_of_iff {n m : Nat} (ρ : Fin n → Fin m)
    (v : Fin n) (w : Fin m) (h : ∀ i, w = ρ i ↔ v = i) (t : LambdaKappa n) :
    varCount w (t.rename ρ) = varCount v t := by
  induction t generalizing m with
  | var i => simp [LambdaKappa.rename, varCount, h i]
  | bot | top => rfl
  | app f a ihf iha =>
    change varCount w (f.rename ρ) + varCount w (a.rename ρ) = varCount v f + varCount v a
    rw [ihf ρ v w h, iha ρ v w h]
  | join a b iha ihb =>
    change varCount w (a.rename ρ) + varCount w (b.rename ρ) = varCount v a + varCount v b
    rw [iha ρ v w h, ihb ρ v w h]
  | kon b ih => exact ih ρ v w h
  | lam b ih =>
    apply ih (liftRen ρ) v.succ w.succ
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [liftRen, Fin.succ_ne_zero]
    · simp [liftRen, Fin.succ_inj, h j]

private theorem varCount_zero_rename_liftRen {n m : Nat} (ρ : Fin n → Fin m)
    (t : LambdaKappa (n + 1)) :
    varCount 0 (t.rename (liftRen ρ)) = varCount 0 t := by
  apply varCount_rename_of_iff (liftRen ρ) 0 0
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [liftRen]
  · simp [liftRen, Ne.symm (Fin.succ_ne_zero _)]

private theorem varCount_rename_of_ne {n m : Nat} (ρ : Fin n → Fin m)
    (w : Fin m) (h : ∀ i, w ≠ ρ i) (t : LambdaKappa n) :
    varCount w (t.rename ρ) = 0 := by
  induction t generalizing m with
  | var i => simp [LambdaKappa.rename, varCount, h i]
  | bot | top => rfl
  | app f a ihf iha =>
    change varCount w (f.rename ρ) + varCount w (a.rename ρ) = 0
    rw [ihf ρ w h, iha ρ w h]
  | join a b iha ihb =>
    change varCount w (a.rename ρ) + varCount w (b.rename ρ) = 0
    rw [iha ρ w h, ihb ρ w h]
  | kon b ih => exact ih ρ w h
  | lam b ih =>
    apply ih (liftRen ρ) w.succ
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [liftRen, Fin.succ_ne_zero]
    · simp [liftRen, Fin.succ_inj, h j]

private theorem varCount_zero_rename_succ {n : Nat} (t : LambdaKappa n) :
    varCount 0 (t.rename Fin.succ) = 0 :=
  varCount_rename_of_ne Fin.succ 0 (fun i => (Fin.succ_ne_zero i).symm) t

private theorem rename_subst_comm {n m k : Nat} (ρ : Fin m → Fin k) (σ : Fin n → LambdaKappa m)
    (t : LambdaKappa n) :
    (t.subst σ).rename ρ = t.subst (fun v => (σ v).rename ρ) := by
  have hren_comp : ∀ {a b c : Nat} (f : Fin a → Fin b) (g : Fin b → Fin c) (u : LambdaKappa a),
      (u.rename f).rename g = u.rename (g ∘ f) := by
    intro a b c f g u
    induction u generalizing b c with
    | var | bot | top => rfl
    | app x y ihx ihy => simp only [LambdaKappa.rename, ihx, ihy]
    | join x y ihx ihy => simp only [LambdaKappa.rename, ihx, ihy]
    | kon x ih => simp only [LambdaKappa.rename, ih]
    | lam x ih =>
      simp only [LambdaKappa.rename, ih]
      congr 2
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
  induction t generalizing m k with
  | var | bot | top => rfl
  | app f a ihf iha => simp only [LambdaKappa.subst, LambdaKappa.rename, ihf, iha]
  | join a b iha ihb => simp only [LambdaKappa.subst, LambdaKappa.rename, iha, ihb]
  | kon b ih => simp only [LambdaKappa.subst, LambdaKappa.rename, ih]
  | lam b ih =>
    simp only [LambdaKappa.subst, LambdaKappa.rename, ih]
    congr 2
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simp only [liftSub, Fin.cases_succ, hren_comp]
    rfl

private theorem subst_rename_comm {n m k : Nat} (ρ : Fin n → Fin m) (σ : Fin m → LambdaKappa k)
    (t : LambdaKappa n) :
    (t.rename ρ).subst σ = t.subst (fun v => σ (ρ v)) := by
  induction t generalizing m k with
  | var | bot | top => rfl
  | app f a ihf iha => simp only [LambdaKappa.subst, LambdaKappa.rename, ihf, iha]
  | join a b iha ihb => simp only [LambdaKappa.subst, LambdaKappa.rename, iha, ihb]
  | kon b ih => simp only [LambdaKappa.subst, LambdaKappa.rename, ih]
  | lam b ih =>
    simp only [LambdaKappa.subst, LambdaKappa.rename, ih]
    congr 2
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private theorem dropZero_rename_liftRen {n m : Nat} (ρ : Fin n → Fin m)
    (t : LambdaKappa (n + 1)) :
    dropZero (t.rename (liftRen ρ)) = (dropZero t).rename ρ := by
  simp only [dropZero, substZero, subst_rename_comm, rename_subst_comm]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem dropZero_rename_succ {n : Nat} (t : LambdaKappa n) :
    dropZero (t.rename Fin.succ) = t := by
  have hid : ∀ {m : Nat} (u : LambdaKappa m), u.subst LambdaKappa.var = u := by
    intro m u
    induction u with
    | var | bot | top => rfl
    | app f a ihf iha => simp only [LambdaKappa.subst, ihf, iha]
    | join a b iha ihb => simp only [LambdaKappa.subst, iha, ihb]
    | kon b ih => simp only [LambdaKappa.subst, ih]
    | @lam m' b ih =>
      simp only [LambdaKappa.subst]
      have h : liftSub (@LambdaKappa.var m') = @LambdaKappa.var (m' + 1) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      rw [h, ih]
  rw [dropZero, substZero, subst_rename_comm]
  exact hid t

private theorem joinConstants_rename {n m : Nat} (ρ : Fin n → Fin m) (a b : LambdaKappa n) :
    joinConstants (a.rename ρ) (b.rename ρ) = (joinConstants a b).rename ρ := by
  cases a <;> cases b <;> rfl

private theorem eagerKon_rename {n m : Nat} (ρ : Fin n → Fin m) (b : LambdaKappa n) :
    eagerKon (b.rename ρ) = (eagerKon b).rename ρ := by
  induction b with
  | bot | top | var | app | lam | kon => rfl
  | join a b iha ihb =>
    simp only [LambdaKappa.rename, eagerKon, iha, ihb, joinConstants_rename]

private theorem eagerLam_rename {n m : Nat} (ρ : Fin n → Fin m) (b : LambdaKappa (n + 1)) :
    eagerLam (b.rename (liftRen ρ)) = (eagerLam b).rename ρ := by
  rw [eagerLam.eq_def, eagerLam.eq_def, varCount_zero_rename_liftRen]
  split_ifs with hz
  · rw [dropZero_rename_liftRen, eagerKon_rename]
  · cases b with
    | bot | top | var | kon | lam => rfl
    | join x y =>
      simp only [LambdaKappa.rename, eagerLam_rename ρ x, eagerLam_rename ρ y, joinConstants_rename]
    | app f a =>
      cases a with
      | bot | top | app | join | kon | lam => rfl
      | var v =>
        simp only [LambdaKappa.rename, varCount_zero_rename_liftRen]
        refine Fin.cases ?_ (fun i => ?_) v
        · simp only [liftRen, Fin.cases_zero, true_and]
          split_ifs
          · exact dropZero_rename_liftRen ρ f
          · rfl
        · simp [liftRen, Fin.succ_ne_zero]; rfl

private theorem apply_reify_rename_aux (k : Nat) :
    (∀ {n m : Nat} (ρ : Fin n → Fin m) (f a : Value n),
      2 * (f.combWeight + a.combWeight) + 1 ≤ k →
      apply (f.rename ρ) (a.rename ρ) = (apply f a).rename ρ) ∧
    (∀ {n m : Nat} (ρ : Fin n → Fin m) (v : Value n),
      2 * v.combWeight ≤ k →
      reify (v.rename ρ) = (reify v).rename ρ) := by
  induction k with
  | zero =>
    constructor
    · intro _ _ _ _ _ hk; omega
    · intro n m ρ v hk
      cases v with
      | term t => simp [Value.rename]
      | _ => simp [Value.combWeight] at hk; try omega
  | succ k ih =>
    obtain ⟨ihA, ihR⟩ := ih
    have hA : ∀ {n m : Nat} (ρ : Fin n → Fin m) (f a : Value n),
        2 * (f.combWeight + a.combWeight) + 1 ≤ k + 1 →
        apply (f.rename ρ) (a.rename ρ) = (apply f a).rename ρ := by
      intro n m ρ f a hk
      cases f with
      | term t =>
        simp only [Value.rename, apply_term, LambdaKappa.rename]
        exact congrArg (fun u => Value.term (.app (t.rename ρ) u))
          (ihR ρ a (by simp [Value.combWeight] at hk ⊢; omega))
      | combK0 | combB0 | combB1 _ | combC0 | combC1 _ | combW0 | combS0 | combS1 _ | combJ0 =>
        simp [Value.rename]
      | combI =>
        cases ha : a.asVar? with
        | some v =>
          have hv : a = .term (.var v) := Value.eq_term_var_of_asVar?_eq_some ha
          subst hv; simp [Value.rename, LambdaKappa.rename]
        | none =>
          rw [apply_of_missing_one_nonvar (by simp [Value.rename, Value.missing]) (by simp [ha]),
            apply_of_missing_one_nonvar rfl ha]
          simp only [Value.rename, LambdaKappa.rename]
          exact congrArg₂ (fun u v => Value.term (.app u v))
            (ihR ρ .combI (by simp [Value.combWeight] at hk ⊢; omega))
            (ihR ρ a (by simp [Value.combWeight] at hk ⊢; omega))
      | combK1 x =>
        cases ha : a.asVar? with
        | some v =>
          have hv : a = .term (.var v) := Value.eq_term_var_of_asVar?_eq_some ha
          subst hv; simp [Value.rename, LambdaKappa.rename]
        | none =>
          rw [apply_of_missing_one_nonvar (by simp [Value.rename, Value.missing]) (by simp [ha]),
            apply_of_missing_one_nonvar rfl ha]
          simp only [Value.rename, LambdaKappa.rename]
          exact congrArg₂ (fun u v => Value.term (.app u v))
            (ihR ρ (.combK1 x) (by simp [Value.combWeight] at hk ⊢; omega))
            (ihR ρ a (by simp [Value.combWeight] at hk ⊢; omega))
      | combB2 x y =>
        cases ha : a.asVar? with
        | some v =>
          have hv : a = .term (.var v) := Value.eq_term_var_of_asVar?_eq_some ha
          subst hv
          have h1 := ihA ρ y (.term (.var v)) (by simp [Value.combWeight] at hk ⊢; omega)
          have hw1 := combWeight_apply_le y (.term (.var v))
          have h2 := ihA ρ x (apply y (.term (.var v))) (by simp [Value.combWeight] at hk hw1 ⊢; omega)
          simp only [Value.rename, LambdaKappa.rename] at h1 h2 ⊢
          rw [apply_combB2_var, apply_combB2_var, h1, h2]
        | none =>
          rw [apply_of_missing_one_nonvar (by simp [Value.rename, Value.missing]) (by simp [ha]),
            apply_of_missing_one_nonvar rfl ha]
          simp only [Value.rename, LambdaKappa.rename]
          exact congrArg₂ (fun u v => Value.term (.app u v))
            (ihR ρ (.combB2 x y) (by simp [Value.combWeight] at hk ⊢; omega))
            (ihR ρ a (by simp [Value.combWeight] at hk ⊢; omega))
      | combC2 x y =>
        cases ha : a.asVar? with
        | some v =>
          have hv : a = .term (.var v) := Value.eq_term_var_of_asVar?_eq_some ha
          subst hv
          have h1 := ihA ρ x (.term (.var v)) (by simp [Value.combWeight] at hk ⊢; omega)
          have hw1 := combWeight_apply_le x (.term (.var v))
          have h2 := ihA ρ (apply x (.term (.var v))) y (by simp [Value.combWeight] at hk hw1 ⊢; omega)
          simp only [Value.rename, LambdaKappa.rename] at h1 h2 ⊢
          rw [apply_combC2_var, apply_combC2_var, h1, h2]
        | none =>
          rw [apply_of_missing_one_nonvar (by simp [Value.rename, Value.missing]) (by simp [ha]),
            apply_of_missing_one_nonvar rfl ha]
          simp only [Value.rename, LambdaKappa.rename]
          exact congrArg₂ (fun u v => Value.term (.app u v))
            (ihR ρ (.combC2 x y) (by simp [Value.combWeight] at hk ⊢; omega))
            (ihR ρ a (by simp [Value.combWeight] at hk ⊢; omega))
      | combW1 x =>
        cases ha : a.asVar? with
        | some v =>
          have hv : a = .term (.var v) := Value.eq_term_var_of_asVar?_eq_some ha
          subst hv
          have h1 := ihA ρ x (.term (.var v)) (by simp [Value.combWeight] at hk ⊢; omega)
          have hw1 := combWeight_apply_le x (.term (.var v))
          have h2 := ihA ρ (apply x (.term (.var v))) (.term (.var v)) (by simp [Value.combWeight] at hk hw1 ⊢; omega)
          simp only [Value.rename, LambdaKappa.rename] at h1 h2 ⊢
          rw [apply_combW1_var, apply_combW1_var, h1, h2]
        | none =>
          rw [apply_of_missing_one_nonvar (by simp [Value.rename, Value.missing]) (by simp [ha]),
            apply_of_missing_one_nonvar rfl ha]
          simp only [Value.rename, LambdaKappa.rename]
          exact congrArg₂ (fun u v => Value.term (.app u v))
            (ihR ρ (.combW1 x) (by simp [Value.combWeight] at hk ⊢; omega))
            (ihR ρ a (by simp [Value.combWeight] at hk ⊢; omega))
      | combS2 x y =>
        cases ha : a.asVar? with
        | some v =>
          have hv : a = .term (.var v) := Value.eq_term_var_of_asVar?_eq_some ha
          subst hv
          have h1 := ihA ρ x (.term (.var v)) (by simp [Value.combWeight] at hk ⊢; omega)
          have h2 := ihA ρ y (.term (.var v)) (by simp [Value.combWeight] at hk ⊢; omega)
          have hw1 := combWeight_apply_le x (.term (.var v))
          have hw2 := combWeight_apply_le y (.term (.var v))
          have h3 := ihA ρ (apply x (.term (.var v))) (apply y (.term (.var v)))
            (by simp [Value.combWeight] at hk hw1 hw2 ⊢; omega)
          simp only [Value.rename, LambdaKappa.rename] at h1 h2 h3 ⊢
          rw [apply_combS2_var, apply_combS2_var, h1, h2, h3]
        | none =>
          rw [apply_of_missing_one_nonvar (by simp [Value.rename, Value.missing]) (by simp [ha]),
            apply_of_missing_one_nonvar rfl ha]
          simp only [Value.rename, LambdaKappa.rename]
          exact congrArg₂ (fun u v => Value.term (.app u v))
            (ihR ρ (.combS2 x y) (by simp [Value.combWeight] at hk ⊢; omega))
            (ihR ρ a (by simp [Value.combWeight] at hk ⊢; omega))
      | combJ1 x =>
        cases ha : a.asVar? with
        | some v =>
          have hv : a = .term (.var v) := Value.eq_term_var_of_asVar?_eq_some ha
          subst hv
          simp only [Value.rename, apply_combJ1_var, LambdaKappa.rename]
          rw [← joinConstants_rename]
          exact congrArg (fun u => Value.term (joinConstants u (.var (ρ v))))
            (ihR ρ x (by simp [Value.combWeight] at hk ⊢; omega))
        | none =>
          rw [apply_of_missing_one_nonvar (by simp [Value.rename, Value.missing]) (by simp [ha]),
            apply_of_missing_one_nonvar rfl ha]
          simp only [Value.rename, LambdaKappa.rename]
          exact congrArg₂ (fun u v => Value.term (.app u v))
            (ihR ρ (.combJ1 x) (by simp [Value.combWeight] at hk ⊢; omega))
            (ihR ρ a (by simp [Value.combWeight] at hk ⊢; omega))
    have hR : ∀ {n m : Nat} (ρ : Fin n → Fin m) (v : Value n),
        2 * v.combWeight ≤ k + 1 →
        reify (v.rename ρ) = (reify v).rename ρ := by
      intro n m ρ v hk
      have hsh1 : ∀ {n m : Nat} (ρ : Fin n → Fin m) (x : Value n),
          (x.rename ρ).rename Fin.succ = (x.rename Fin.succ).rename (liftRen ρ) := by
        intro n m ρ x
        rw [Value.rename_comp, Value.rename_comp]
        rfl
      have hsh2 : ∀ {n m : Nat} (ρ : Fin n → Fin m) (x : Value n),
          (x.rename ρ).rename (Fin.succ ∘ Fin.succ) =
            (x.rename (Fin.succ ∘ Fin.succ)).rename (liftRen (liftRen ρ)) := by
        intro n m ρ x
        rw [Value.rename_comp, Value.rename_comp]
        rfl
      cases v with
      | term t => simp [Value.rename]
      | combI =>
        simp only [Value.rename, reify_combI, ← eagerLam_rename]
        rfl
      | combK0 =>
        simp only [Value.rename, reify_combK0, ← eagerLam_rename]
        rfl
      | combK1 x =>
        simp only [Value.rename, reify_combK1, ← eagerLam_rename, hsh1]
        exact congrArg eagerLam (ihR (liftRen ρ) (x.rename Fin.succ)
          (by simp [Value.combWeight] at hk ⊢; omega))
      | combB0 =>
        simp only [Value.rename, reify_combB0, apply_term, reify_term, ← eagerLam_rename]
        rfl
      | combB1 x =>
        simp only [Value.rename, reify_combB1, ← eagerLam_rename, hsh2]
        have h1 : apply (.term (.var 1) : Value (m + 2)) (.term (.var 0)) =
            (apply (.term (.var 1) : Value (n + 2)) (.term (.var 0))).rename (liftRen (liftRen ρ)) := by
          simp only [apply_term, reify_term, Value.rename, LambdaKappa.rename]
          rfl
        rw [h1]
        have h2 := ihA (liftRen (liftRen ρ)) (x.rename (Fin.succ ∘ Fin.succ))
          (apply (.term (.var 1)) (.term (.var 0))) (by simp [Value.combWeight] at hk ⊢; omega)
        rw [h2]
        have hw := combWeight_apply_le (x.rename (Fin.succ ∘ Fin.succ))
          (apply (.term (.var 1)) (.term (.var 0)))
        exact congrArg (fun u => eagerLam (eagerLam u))
          (ihR (liftRen (liftRen ρ)) _ (by simp [Value.combWeight] at hk hw ⊢; omega))
      | combB2 x y =>
        simp only [Value.rename, reify_combB2, ← eagerLam_rename, hsh1]
        have h1 := ihA (liftRen ρ) (y.rename Fin.succ) (.term (.var 0))
          (by simp [Value.combWeight] at hk ⊢; omega)
        have hw1 := combWeight_apply_le (y.rename Fin.succ) (.term (.var 0))
        have h2 := ihA (liftRen ρ) (x.rename Fin.succ) (apply (y.rename Fin.succ) (.term (.var 0)))
          (by simp [Value.combWeight] at hk hw1 ⊢; omega)
        have hw2 := combWeight_apply_le (x.rename Fin.succ) (apply (y.rename Fin.succ) (.term (.var 0)))
        rw [show (.term (.var 0) : Value (m + 1)) = (.term (.var 0) : Value (n + 1)).rename (liftRen ρ) from rfl,
          h1, h2]
        exact congrArg eagerLam (ihR (liftRen ρ) _ (by simp [Value.combWeight] at hk hw1 hw2 ⊢; omega))
      | combC0 =>
        simp only [Value.rename, reify_combC0, apply_term, reify_term, ← eagerLam_rename]
        rfl
      | combC1 x =>
        simp only [Value.rename, reify_combC1, ← eagerLam_rename, hsh2]
        have h1 := ihA (liftRen (liftRen ρ)) (x.rename (Fin.succ ∘ Fin.succ)) (.term (.var 0))
          (by simp [Value.combWeight] at hk ⊢; omega)
        have hw1 := combWeight_apply_le (x.rename (Fin.succ ∘ Fin.succ)) (.term (.var 0))
        have h2 := ihA (liftRen (liftRen ρ)) (apply (x.rename (Fin.succ ∘ Fin.succ)) (.term (.var 0))) (.term (.var 1))
          (by simp [Value.combWeight] at hk hw1 ⊢; omega)
        have hw2 := combWeight_apply_le (apply (x.rename (Fin.succ ∘ Fin.succ)) (.term (.var 0))) (.term (.var 1))
        rw [show (.term (.var 0) : Value (m + 2)) = (.term (.var 0) : Value (n + 2)).rename (liftRen (liftRen ρ)) from rfl,
          show (.term (.var 1) : Value (m + 2)) = (.term (.var 1) : Value (n + 2)).rename (liftRen (liftRen ρ)) from rfl,
          h1, h2]
        exact congrArg (fun u => eagerLam (eagerLam u))
          (ihR (liftRen (liftRen ρ)) _ (by simp [Value.combWeight] at hk hw1 hw2 ⊢; omega))
      | combC2 x y =>
        simp only [Value.rename, reify_combC2, ← eagerLam_rename, hsh1]
        have h1 := ihA (liftRen ρ) (x.rename Fin.succ) (.term (.var 0))
          (by simp [Value.combWeight] at hk ⊢; omega)
        have hw1 := combWeight_apply_le (x.rename Fin.succ) (.term (.var 0))
        have h2 := ihA (liftRen ρ) (apply (x.rename Fin.succ) (.term (.var 0))) (y.rename Fin.succ)
          (by simp [Value.combWeight] at hk hw1 ⊢; omega)
        have hw2 := combWeight_apply_le (apply (x.rename Fin.succ) (.term (.var 0))) (y.rename Fin.succ)
        rw [show (.term (.var 0) : Value (m + 1)) = (.term (.var 0) : Value (n + 1)).rename (liftRen ρ) from rfl,
          h1, h2]
        exact congrArg eagerLam (ihR (liftRen ρ) _ (by simp [Value.combWeight] at hk hw1 hw2 ⊢; omega))
      | combW0 =>
        simp only [Value.rename, reify_combW0, apply_term, reify_term, ← eagerLam_rename]
        rfl
      | combW1 x =>
        simp only [Value.rename, reify_combW1, ← eagerLam_rename, hsh1]
        have h1 := ihA (liftRen ρ) (x.rename Fin.succ) (.term (.var 0))
          (by simp [Value.combWeight] at hk ⊢; omega)
        have hw1 := combWeight_apply_le (x.rename Fin.succ) (.term (.var 0))
        have h2 := ihA (liftRen ρ) (apply (x.rename Fin.succ) (.term (.var 0))) (.term (.var 0))
          (by simp [Value.combWeight] at hk hw1 ⊢; omega)
        have hw2 := combWeight_apply_le (apply (x.rename Fin.succ) (.term (.var 0))) (.term (.var 0))
        rw [show (.term (.var 0) : Value (m + 1)) = (.term (.var 0) : Value (n + 1)).rename (liftRen ρ) from rfl,
          h1, h2]
        exact congrArg eagerLam (ihR (liftRen ρ) _ (by simp [Value.combWeight] at hk hw1 hw2 ⊢; omega))
      | combS0 =>
        simp only [Value.rename, reify_combS0, apply_term, reify_term, ← eagerLam_rename]
        rfl
      | combS1 x =>
        simp only [Value.rename, reify_combS1, ← eagerLam_rename, hsh2]
        have h1 := ihA (liftRen (liftRen ρ)) (x.rename (Fin.succ ∘ Fin.succ)) (.term (.var 0))
          (by simp [Value.combWeight] at hk ⊢; omega)
        have hw1 := combWeight_apply_le (x.rename (Fin.succ ∘ Fin.succ)) (.term (.var 0))
        have h2 : apply (.term (.var 1) : Value (m + 2)) (.term (.var 0)) =
            (apply (.term (.var 1) : Value (n + 2)) (.term (.var 0))).rename (liftRen (liftRen ρ)) := by
          simp only [apply_term, reify_term, Value.rename, LambdaKappa.rename]
          rfl
        have h3 := ihA (liftRen (liftRen ρ)) (apply (x.rename (Fin.succ ∘ Fin.succ)) (.term (.var 0)))
          (apply (.term (.var 1)) (.term (.var 0)))
          (by simp [Value.combWeight] at hk hw1 ⊢; omega)
        have hw3 := combWeight_apply_le (apply (x.rename (Fin.succ ∘ Fin.succ)) (.term (.var 0)))
          (apply (.term (.var 1)) (.term (.var 0)))
        rw [h2,
          show (.term (.var 0) : Value (m + 2)) = (.term (.var 0) : Value (n + 2)).rename (liftRen (liftRen ρ)) from rfl,
          h1, h3]
        exact congrArg (fun u => eagerLam (eagerLam u))
          (ihR (liftRen (liftRen ρ)) _ (by simp [Value.combWeight] at hk hw1 hw3 ⊢; omega))
      | combS2 x y =>
        simp only [Value.rename, reify_combS2, ← eagerLam_rename, hsh1]
        have h1 := ihA (liftRen ρ) (x.rename Fin.succ) (.term (.var 0))
          (by simp [Value.combWeight] at hk ⊢; omega)
        have h2 := ihA (liftRen ρ) (y.rename Fin.succ) (.term (.var 0))
          (by simp [Value.combWeight] at hk ⊢; omega)
        have hw1 := combWeight_apply_le (x.rename Fin.succ) (.term (.var 0))
        have hw2 := combWeight_apply_le (y.rename Fin.succ) (.term (.var 0))
        have h3 := ihA (liftRen ρ) (apply (x.rename Fin.succ) (.term (.var 0)))
          (apply (y.rename Fin.succ) (.term (.var 0)))
          (by simp [Value.combWeight] at hk hw1 hw2 ⊢; omega)
        have hw3 := combWeight_apply_le (apply (x.rename Fin.succ) (.term (.var 0)))
          (apply (y.rename Fin.succ) (.term (.var 0)))
        rw [show (.term (.var 0) : Value (m + 1)) = (.term (.var 0) : Value (n + 1)).rename (liftRen ρ) from rfl,
          h1, h2, h3]
        exact congrArg eagerLam (ihR (liftRen ρ) _ (by simp [Value.combWeight] at hk hw1 hw2 hw3 ⊢; omega))
      | combJ0 =>
        simp only [Value.rename, reify_combJ0, ← eagerLam_rename]
        rfl
      | combJ1 x =>
        simp only [Value.rename, reify_combJ1, ← eagerLam_rename, ← joinConstants_rename, hsh1]
        rw [ihR (liftRen ρ) (x.rename Fin.succ) (by simp [Value.combWeight] at hk ⊢; omega)]
        rfl
    exact ⟨hA, hR⟩

theorem apply_rename {n m : Nat} (ρ : Fin n → Fin m) (f a : Value n) :
    apply (f.rename ρ) (a.rename ρ) = (apply f a).rename ρ :=
  (apply_reify_rename_aux _).1 ρ f a le_rfl

theorem reify_rename {n m : Nat} (ρ : Fin n → Fin m) (v : Value n) :
    reify (v.rename ρ) = (reify v).rename ρ :=
  (apply_reify_rename_aux _).2 ρ v le_rfl

theorem eval_rename {n m : Nat} (ρ : Fin n → Fin m) (p : Pidgin n) :
    eval (p.rename ρ) = (eval p).rename ρ := by
  induction p generalizing m with
  | var | top | bot | I | K | B | C | W | S | J => rfl
  | abs body ih =>
    simp only [Pidgin.rename, eval, Value.rename, ih, reify_rename, eagerLam_rename]
  | app lhs rhs ihl ihr =>
    simp only [Pidgin.rename, eval, ihl, ihr, apply_rename]
  | comp lhs rhs ihl ihr =>
    simp only [Pidgin.rename, eval, Value.rename, ihl, ihr]
  | tran lhs rhs ihl ihr =>
    simp only [Pidgin.rename, eval, Value.rename, ihl, ihr]
  | subs lhs rhs ihl ihr =>
    simp only [Pidgin.rename, eval, Value.rename, ihl, ihr]
  | join lhs rhs ihl ihr =>
    simp only [Pidgin.rename, eval, Value.rename, ihl, ihr, reify_rename, joinConstants_rename]

/-- Reifying any `Value` equals applying its shifted copy to `.var 0`,
reifying, and wrapping in `eagerLam`. -/
theorem reify_eq_eagerLam_apply_var0 {n : Nat} (v : Value n) :
    reify v = eagerLam (reify (apply (v.rename Fin.succ) (.term (.var 0)))) := by
  cases v with
  | term t =>
    simp only [Value.rename, reify_term, apply_term]
    rw [eagerLam.eq_def]
    have hvc : varCount 0 (LambdaKappa.app (t.rename Fin.succ) (.var 0)) = 1 := by
      change varCount 0 (t.rename Fin.succ) + 1 = 1
      rw [varCount_zero_rename_succ]
    rw [ite_eq_right (by omega)]
    dsimp only
    rw [ite_eq_left ⟨rfl, varCount_zero_rename_succ t⟩, dropZero_rename_succ]
  | combI | combK1 _ | combB2 _ _ | combC2 _ _ | combW1 _ | combS2 _ _ | combJ1 _ =>
    simp [Value.rename]
  | combK0 | combB0 | combC0 | combW0 | combS0 | combJ0 =>
    simp [Value.rename, LambdaKappa.rename]
  | combB1 x | combC1 x | combS1 x =>
    simp [Value.rename, Value.rename_comp, LambdaKappa.rename]

/-! ### Denotational soundness -/

namespace Pidgin

def combB {n : Nat} : LambdaKappa n :=
  .lam (.lam (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))
def combC {n : Nat} : LambdaKappa n :=
  .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.var 1))))
def combS {n : Nat} : LambdaKappa n :=
  .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))

/-- Direct translation of pure Pidgin syntax into `LambdaKappa` for defining
its contextual denotation. -/
def toLambdaKappa {n : Nat} : Pidgin n → LambdaKappa n
  | .top => .top
  | .bot => .bot
  | .I => .lam (.var 0)
  | .K => .lam (.lam (.var 1))
  | .B => combB
  | .C => combC
  | .W => .lam (.lam (.app (.app (.var 1) (.var 0)) (.var 0)))
  | .S => combS
  | .J => .lam (.lam (.join (.var 1) (.var 0)))
  | .var v => .var v
  | .abs body => .lam (toLambdaKappa body)
  | .app f a => .app (toLambdaKappa f) (toLambdaKappa a)
  | .comp f g => .app (.app combB (toLambdaKappa f)) (toLambdaKappa g)
  | .tran f g => .app (.app combC (toLambdaKappa f)) (toLambdaKappa g)
  | .subs f g => .app (.app combS (toLambdaKappa f)) (toLambdaKappa g)
  | .join a b => .join (toLambdaKappa a) (toLambdaKappa b)

/-- Contextual denotation of a pure Pidgin term. -/
def denote {n : Nat} (env : Fin n → Behavior) (p : Pidgin n) : Behavior :=
  LambdaKappa.denote env (toLambdaKappa p)

@[simp] theorem denote_var {n : Nat} (env : Fin n → Behavior) (v : Fin n) :
    denote env (.var v) = env v := rfl
@[simp] theorem denote_bot {n : Nat} (env : Fin n → Behavior) :
    denote env .bot = ⊥ := Observation.Behavior.denote_bottom
@[simp] theorem denote_top {n : Nat} (env : Fin n → Behavior) :
    denote env .top = Top.top := Observation.Behavior.denote_top
@[simp] theorem denote_app {n : Nat} (env : Fin n → Behavior) (f a : Pidgin n) :
    denote env (.app f a) = Behavior.app (denote env f) (denote env a) := rfl
@[simp] theorem denote_join {n : Nat} (env : Fin n → Behavior) (a b : Pidgin n) :
    denote env (.join a b) = denote env a ⊔ denote env b := LambdaKappa.denote_join ..
@[simp] theorem denote_abs_apply {n : Nat} (env : Fin n → Behavior) (body : Pidgin (n + 1))
    (x : Behavior) :
    Behavior.app (denote env (.abs body)) x = denote (Fin.cases x env) body :=
  denote_lam_apply env (toLambdaKappa body) x

@[simp] theorem denote_I_apply {n : Nat} (env : Fin n → Behavior) (x : Behavior) :
    Behavior.app (denote env .I) x = x :=
  denote_lam_apply env (.var 0) x

@[simp] theorem denote_K_apply {n : Nat} (env : Fin n → Behavior) (x y : Behavior) :
    Behavior.app (Behavior.app (denote env .K) x) y = x := by
  rw [denote, toLambdaKappa, denote_lam_apply, denote_lam_apply]; rfl

@[simp] theorem denote_B_apply {n : Nat} (env : Fin n → Behavior) (x y z : Behavior) :
    Behavior.app (Behavior.app (Behavior.app (denote env .B) x) y) z =
      Behavior.app x (Behavior.app y z) := by
  rw [denote, toLambdaKappa, combB, denote_lam_apply, denote_lam_apply, denote_lam_apply]; rfl

@[simp] theorem denote_C_apply {n : Nat} (env : Fin n → Behavior) (x y z : Behavior) :
    Behavior.app (Behavior.app (Behavior.app (denote env .C) x) y) z =
      Behavior.app (Behavior.app x z) y := by
  rw [denote, toLambdaKappa, combC, denote_lam_apply, denote_lam_apply, denote_lam_apply]; rfl

@[simp] theorem denote_W_apply {n : Nat} (env : Fin n → Behavior) (x y : Behavior) :
    Behavior.app (Behavior.app (denote env .W) x) y = Behavior.app (Behavior.app x y) y := by
  rw [denote, toLambdaKappa, denote_lam_apply, denote_lam_apply]; rfl

@[simp] theorem denote_S_apply {n : Nat} (env : Fin n → Behavior) (x y z : Behavior) :
    Behavior.app (Behavior.app (Behavior.app (denote env .S) x) y) z =
      Behavior.app (Behavior.app x z) (Behavior.app y z) := by
  rw [denote, toLambdaKappa, combS, denote_lam_apply, denote_lam_apply, denote_lam_apply]; rfl

@[simp] theorem denote_J_apply {n : Nat} (env : Fin n → Behavior) (x y : Behavior) :
    Behavior.app (Behavior.app (denote env .J) x) y = x ⊔ y := by
  rw [denote, toLambdaKappa, denote_lam_apply, denote_lam_apply, LambdaKappa.denote_join]; rfl

@[simp] theorem denote_comp_apply {n : Nat} (env : Fin n → Behavior) (f g : Pidgin n)
    (x : Behavior) :
    Behavior.app (denote env (.comp f g)) x = Behavior.app (denote env f) (Behavior.app (denote env g) x) :=
  denote_B_apply env (denote env f) (denote env g) x

@[simp] theorem denote_tran_apply {n : Nat} (env : Fin n → Behavior) (f g : Pidgin n)
    (x : Behavior) :
    Behavior.app (denote env (.tran f g)) x = Behavior.app (Behavior.app (denote env f) x) (denote env g) :=
  denote_C_apply env (denote env f) (denote env g) x

@[simp] theorem denote_subs_apply {n : Nat} (env : Fin n → Behavior) (f g : Pidgin n)
    (x : Behavior) :
    Behavior.app (denote env (.subs f g)) x =
      Behavior.app (Behavior.app (denote env f) x) (Behavior.app (denote env g) x) :=
  denote_S_apply env (denote env f) (denote env g) x

theorem denote_rename {n m : Nat} (p : Pidgin n) (ρ : Fin n → Fin m) (env : Fin m → Behavior) :
    denote env (p.rename ρ) = denote (fun v => env (ρ v)) p := by
  induction p generalizing m with
  | var => rfl
  | top | bot => rfl
  | I | K | B | C | W | S | J =>
    simp only [rename]
    apply Observation.Behavior.ext; intro x
    first
    | (rw [denote_I_apply, denote_I_apply])
    | (apply Observation.Behavior.ext; intro y; first
      | (rw [denote_K_apply, denote_K_apply])
      | (rw [denote_W_apply, denote_W_apply])
      | (rw [denote_J_apply, denote_J_apply])
      | (apply Observation.Behavior.ext; intro z; first
        | (rw [denote_B_apply, denote_B_apply])
        | (rw [denote_C_apply, denote_C_apply])
        | (rw [denote_S_apply, denote_S_apply])))
  | abs body ih =>
    apply Observation.Behavior.ext; intro x
    rw [rename, denote_abs_apply, denote_abs_apply, ih]
    congr 1
    funext v
    exact Fin.cases rfl (fun _ => rfl) v
  | app f a ihf iha =>
    exact congrArg₂ Behavior.app (ihf ρ env) (iha ρ env)
  | comp f g ihf ihg =>
    apply Observation.Behavior.ext; intro x
    rw [rename, denote_comp_apply, denote_comp_apply, ihf ρ env, ihg ρ env]
  | tran f g ihf ihg =>
    apply Observation.Behavior.ext; intro x
    rw [rename, denote_tran_apply, denote_tran_apply, ihf ρ env, ihg ρ env]
  | subs f g ihf ihg =>
    apply Observation.Behavior.ext; intro x
    rw [rename, denote_subs_apply, denote_subs_apply, ihf ρ env, ihg ρ env]
  | join a b iha ihb =>
    rw [rename, denote_join, denote_join, iha ρ env, ihb ρ env]

theorem denote_dropZero_of_varCount_zero {n : Nat} {p : Pidgin (n + 1)}
    (ha : absFree p) (hv : varCount 0 p = 0) (env : Fin n → Behavior) (x : Behavior) :
    denote env p.dropZero = denote (Fin.cases x env) p := by
  have h := rename_dropZero_of_varCount_zero ha hv
  conv_rhs => rw [← h]
  rw [denote_rename]
  rfl

end Pidgin

theorem denote_toPidgin {n : Nat} (env : Fin n → Behavior) (t : LambdaKappa n) :
    Pidgin.denote env (toPidgin t) = LambdaKappa.denote env t := by
  induction t with
  | var | bot | top => rfl
  | app f a ihf iha => exact congrArg₂ Behavior.app (ihf env) (iha env)
  | join a b iha ihb => rw [toPidgin, Pidgin.denote_join, denote_join, iha env, ihb env]
  | kon b ih =>
    apply Observation.Behavior.ext; intro x
    rw [toPidgin, Pidgin.denote_app, Pidgin.denote_K_apply, denote_kon_apply, ih env]
  | lam b ih =>
    apply Observation.Behavior.ext; intro x
    rw [toPidgin, Pidgin.denote_abs_apply, denote_lam_apply, ih]

theorem varCount_zero_of_tryAbstract_none {n : Nat} :
    ∀ {p : Pidgin (n + 1)}, p.absFree → tryAbstract p = none → Pidgin.varCount 0 p = 0
  | .top, _, _ | .bot, _, _ | .I, _, _ | .K, _, _ | .B, _, _ | .C, _, _
  | .W, _, _ | .S, _, _ | .J, _, _ => rfl
  | .var v, _, h => by
    revert h
    refine Fin.cases ?_ (fun _ _ => rfl) v
    intro h; simp [tryAbstract] at h
  | .abs _, ha, _ => ha.elim
  | .app l r, ha, h => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l <;> cases hr : tryAbstract r
    · simp only [Pidgin.varCount, varCount_zero_of_tryAbstract_none ha.1 hl,
        varCount_zero_of_tryAbstract_none ha.2 hr]
    · rename_i ra; cases ra <;> simp [hl, hr] at h
    · simp [hl, hr] at h
    · rename_i la ra; cases ra <;> simp [hl, hr] at h
  | .comp l r, ha, h => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l <;> cases hr : tryAbstract r
    · simp only [Pidgin.varCount, varCount_zero_of_tryAbstract_none ha.1 hl,
        varCount_zero_of_tryAbstract_none ha.2 hr]
    · rename_i ra; cases ra <;> simp [hl, hr] at h
    · simp [hl, hr] at h
    · rename_i la ra; cases ra <;> simp [hl, hr] at h
  | .tran l r, ha, h => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l <;> cases hr : tryAbstract r
    · simp only [Pidgin.varCount, varCount_zero_of_tryAbstract_none ha.1 hl,
        varCount_zero_of_tryAbstract_none ha.2 hr]
    · rename_i ra; cases ra <;> simp [hl, hr] at h
    · simp [hl, hr] at h
    · rename_i la ra; cases ra <;> simp [hl, hr] at h
  | .subs l r, ha, h => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l <;> cases hr : tryAbstract r
    · simp only [Pidgin.varCount, varCount_zero_of_tryAbstract_none ha.1 hl,
        varCount_zero_of_tryAbstract_none ha.2 hr]
    · rename_i ra; cases ra <;> simp [hl, hr] at h
    · simp [hl, hr] at h
    · rename_i la ra; cases ra <;> simp [hl, hr] at h
  | .join l r, ha, h => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l <;> cases hr : tryAbstract r
    · simp only [Pidgin.varCount, varCount_zero_of_tryAbstract_none ha.1 hl,
        varCount_zero_of_tryAbstract_none ha.2 hr]
    · rename_i ra; by_cases hI : ra = .I <;> simp [hl, hr, hI] at h
    · rename_i la; by_cases hI : la = .I <;> simp [hl, hr, hI] at h
    · rename_i la ra; by_cases hI : la = .I <;> by_cases hJ : ra = .I <;> simp [hl, hr, hI, hJ] at h

theorem denote_compOpt_apply {n : Nat} (env : Fin n → Behavior)
    (c f : Pidgin n) (x : Behavior) :
    Behavior.app (Pidgin.denote env (compOpt c f)) x =
      Behavior.app (Pidgin.denote env c) (Behavior.app (Pidgin.denote env f) x) := by
  cases f <;> simp [compOpt]

theorem absFree_compOpt {n : Nat} {c f : Pidgin n} (hc : c.absFree) (hf : f.absFree) :
    (compOpt c f).absFree := by
  cases f <;> first | exact hc | exact ⟨hc, hf⟩

theorem denote_tryAbstract_some {n : Nat} :
    ∀ {p : Pidgin (n + 1)} {q : Pidgin n}, p.absFree → tryAbstract p = some q →
      ∀ (env : Fin n → Behavior) (x : Behavior),
        Behavior.app (Pidgin.denote env q) x = Pidgin.denote (Fin.cases x env) p
  | .var v, q, _, h, env, x => by
    revert h
    refine Fin.cases ?_ (fun i h => ?_) v
    · intro h; simp only [tryAbstract, ↓reduceIte, Option.some.injEq] at h; subst h
      exact Pidgin.denote_I_apply env x
    · simp [tryAbstract, Fin.succ_ne_zero] at h
  | .top, _, _, h, _, _ | .bot, _, _, h, _, _ | .I, _, _, h, _, _ | .K, _, _, h, _, _
  | .B, _, _, h, _, _ | .C, _, _, h, _, _ | .W, _, _, h, _, _ | .S, _, _, h, _, _
  | .J, _, _, h, _, _ => by simp [tryAbstract] at h
  | .abs _, _, ha, _, _, _ => ha.elim
  | .app l r, q, ha, h, env, x => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l with
    | none =>
      have hvl := varCount_zero_of_tryAbstract_none ha.1 hl
      have hdl := Pidgin.denote_dropZero_of_varCount_zero ha.1 hvl env x
      cases hr : tryAbstract r with
      | none => simp [hl, hr] at h
      | some ra =>
        have ihr := denote_tryAbstract_some ha.2 hr env x
        cases ra with
        | I =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          rw [Pidgin.denote_I_apply] at ihr
          exact congrArg₂ Behavior.app hdl ihr
        | _ =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          rw [Pidgin.denote_comp_apply, hdl, ihr]; rfl
    | some la =>
      have ihl := denote_tryAbstract_some ha.1 hl env x
      cases hr : tryAbstract r with
      | none =>
        have hvr := varCount_zero_of_tryAbstract_none ha.2 hr
        have hdr := Pidgin.denote_dropZero_of_varCount_zero ha.2 hvr env x
        simp only [hl, hr, Option.some.injEq] at h; subst h
        rw [Pidgin.denote_tran_apply, ihl, hdr]; rfl
      | some ra =>
        have ihr := denote_tryAbstract_some ha.2 hr env x
        cases ra with
        | I =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          rw [Pidgin.denote_I_apply] at ihr
          rw [Pidgin.denote_app, Pidgin.denote_W_apply]
          exact congrArg₂ Behavior.app ihl ihr
        | _ =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          rw [Pidgin.denote_subs_apply, ihl, ihr]; rfl
  | .comp l r, q, ha, h, env, x => by
    simp only [tryAbstract] at h
    have hcomp_eq : ∀ (a b : Pidgin (n + 1)),
        Pidgin.denote (Fin.cases x env) (.comp a b) =
          Behavior.app (Behavior.app (Pidgin.denote env .B) (Pidgin.denote (Fin.cases x env) a))
            (Pidgin.denote (Fin.cases x env) b) := by
      intro a b; apply Observation.Behavior.ext; intro y
      rw [Pidgin.denote_comp_apply, Pidgin.denote_B_apply]
    cases hl : tryAbstract l with
    | none =>
      have hvl := varCount_zero_of_tryAbstract_none ha.1 hl
      have hdl := Pidgin.denote_dropZero_of_varCount_zero ha.1 hvl env x
      cases hr : tryAbstract r with
      | none => simp [hl, hr] at h
      | some ra =>
        have ihr := denote_tryAbstract_some ha.2 hr env x
        cases ra with
        | I =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          rw [Pidgin.denote_I_apply] at ihr
          rw [hcomp_eq, Pidgin.denote_app, hdl]
          exact congrArg (Behavior.app _) ihr
        | _ =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          rw [hcomp_eq, Pidgin.denote_comp_apply, Pidgin.denote_app, hdl, ihr]
    | some la =>
      have ihl := denote_tryAbstract_some ha.1 hl env x
      have hlca : Behavior.app (Pidgin.denote env (compOpt .B la)) x =
          Behavior.app (Pidgin.denote env .B) (Pidgin.denote (Fin.cases x env) l) := by
        rw [denote_compOpt_apply, ihl]
      cases hr : tryAbstract r with
      | none =>
        have hvr := varCount_zero_of_tryAbstract_none ha.2 hr
        have hdr := Pidgin.denote_dropZero_of_varCount_zero ha.2 hvr env x
        simp only [hl, hr, Option.some.injEq] at h; subst h
        rw [hcomp_eq, Pidgin.denote_tran_apply, hlca, hdr]
      | some ra =>
        have ihr := denote_tryAbstract_some ha.2 hr env x
        cases ra with
        | I =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          rw [Pidgin.denote_I_apply] at ihr
          rw [hcomp_eq, Pidgin.denote_app, Pidgin.denote_W_apply]
          exact congrArg₂ Behavior.app hlca ihr
        | _ =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          rw [hcomp_eq, Pidgin.denote_subs_apply, hlca, ihr]
  | .tran l r, q, ha, h, env, x => by
    simp only [tryAbstract] at h
    have htran_eq : ∀ (a b : Pidgin (n + 1)),
        Pidgin.denote (Fin.cases x env) (.tran a b) =
          Behavior.app (Behavior.app (Pidgin.denote env .C) (Pidgin.denote (Fin.cases x env) a))
            (Pidgin.denote (Fin.cases x env) b) := by
      intro a b; apply Observation.Behavior.ext; intro y
      rw [Pidgin.denote_tran_apply, Pidgin.denote_C_apply]
    cases hl : tryAbstract l with
    | none =>
      have hvl := varCount_zero_of_tryAbstract_none ha.1 hl
      have hdl := Pidgin.denote_dropZero_of_varCount_zero ha.1 hvl env x
      cases hr : tryAbstract r with
      | none => simp [hl, hr] at h
      | some ra =>
        have ihr := denote_tryAbstract_some ha.2 hr env x
        cases ra with
        | I =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          rw [Pidgin.denote_I_apply] at ihr
          rw [htran_eq, Pidgin.denote_app, hdl]
          exact congrArg (Behavior.app _) ihr
        | _ =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          rw [htran_eq, Pidgin.denote_comp_apply, Pidgin.denote_app, hdl, ihr]
    | some la =>
      have ihl := denote_tryAbstract_some ha.1 hl env x
      have hlta : Behavior.app (Pidgin.denote env (compOpt .C la)) x =
          Behavior.app (Pidgin.denote env .C) (Pidgin.denote (Fin.cases x env) l) := by
        rw [denote_compOpt_apply, ihl]
      cases hr : tryAbstract r with
      | none =>
        have hvr := varCount_zero_of_tryAbstract_none ha.2 hr
        have hdr := Pidgin.denote_dropZero_of_varCount_zero ha.2 hvr env x
        simp only [hl, hr, Option.some.injEq] at h; subst h
        rw [htran_eq, Pidgin.denote_tran_apply, hlta, hdr]
      | some ra =>
        have ihr := denote_tryAbstract_some ha.2 hr env x
        cases ra with
        | I =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          rw [Pidgin.denote_I_apply] at ihr
          rw [htran_eq, Pidgin.denote_app, Pidgin.denote_W_apply]
          exact congrArg₂ Behavior.app hlta ihr
        | _ =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          rw [htran_eq, Pidgin.denote_subs_apply, hlta, ihr]
  | .subs l r, q, ha, h, env, x => by
    simp only [tryAbstract] at h
    have hsubs_eq : ∀ (a b : Pidgin (n + 1)),
        Pidgin.denote (Fin.cases x env) (.subs a b) =
          Behavior.app (Behavior.app (Pidgin.denote env .S) (Pidgin.denote (Fin.cases x env) a))
            (Pidgin.denote (Fin.cases x env) b) := by
      intro a b; apply Observation.Behavior.ext; intro y
      rw [Pidgin.denote_subs_apply, Pidgin.denote_S_apply]
    cases hl : tryAbstract l with
    | none =>
      have hvl := varCount_zero_of_tryAbstract_none ha.1 hl
      have hdl := Pidgin.denote_dropZero_of_varCount_zero ha.1 hvl env x
      cases hr : tryAbstract r with
      | none => simp [hl, hr] at h
      | some ra =>
        have ihr := denote_tryAbstract_some ha.2 hr env x
        cases ra with
        | I =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          rw [Pidgin.denote_I_apply] at ihr
          rw [hsubs_eq, Pidgin.denote_app, hdl]
          exact congrArg (Behavior.app _) ihr
        | _ =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          rw [hsubs_eq, Pidgin.denote_comp_apply, Pidgin.denote_app, hdl, ihr]
    | some la =>
      have ihl := denote_tryAbstract_some ha.1 hl env x
      have hlsa : Behavior.app (Pidgin.denote env (compOpt .S la)) x =
          Behavior.app (Pidgin.denote env .S) (Pidgin.denote (Fin.cases x env) l) := by
        rw [denote_compOpt_apply, ihl]
      cases hr : tryAbstract r with
      | none =>
        have hvr := varCount_zero_of_tryAbstract_none ha.2 hr
        have hdr := Pidgin.denote_dropZero_of_varCount_zero ha.2 hvr env x
        simp only [hl, hr, Option.some.injEq] at h; subst h
        rw [hsubs_eq, Pidgin.denote_tran_apply, hlsa, hdr]
      | some ra =>
        have ihr := denote_tryAbstract_some ha.2 hr env x
        cases ra with
        | I =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          rw [Pidgin.denote_I_apply] at ihr
          rw [hsubs_eq, Pidgin.denote_app, Pidgin.denote_W_apply]
          exact congrArg₂ Behavior.app hlsa ihr
        | _ =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          rw [hsubs_eq, Pidgin.denote_subs_apply, hlsa, ihr]
  | .join l r, q, ha, h, env, x => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l with
    | none =>
      have hvl := varCount_zero_of_tryAbstract_none ha.1 hl
      have hdl := Pidgin.denote_dropZero_of_varCount_zero ha.1 hvl env x
      cases hr : tryAbstract r with
      | none => simp [hl, hr] at h
      | some ra =>
        have ihr := denote_tryAbstract_some ha.2 hr env x
        by_cases hJ : ra = .I
        · subst hJ
          simp only [hl, hr, ↓reduceIte, Option.some.injEq] at h; subst h
          rw [Pidgin.denote_I_apply] at ihr
          rw [Pidgin.denote_app, Pidgin.denote_J_apply, Pidgin.denote_join]
          exact congrArg₂ (· ⊔ ·) hdl ihr
        · simp only [hl, hr, hJ, ↓reduceIte, Option.some.injEq] at h; subst h
          rw [Pidgin.denote_comp_apply, Pidgin.denote_app, Pidgin.denote_J_apply,
            Pidgin.denote_join, hdl, ihr]
    | some la =>
      have ihl := denote_tryAbstract_some ha.1 hl env x
      cases hr : tryAbstract r with
      | none =>
        have hvr := varCount_zero_of_tryAbstract_none ha.2 hr
        have hdr := Pidgin.denote_dropZero_of_varCount_zero ha.2 hvr env x
        by_cases hI : la = .I
        · subst hI
          simp only [hl, hr, ↓reduceIte, Option.some.injEq] at h; subst h
          rw [Pidgin.denote_I_apply] at ihl
          rw [Pidgin.denote_app, Pidgin.denote_J_apply, Pidgin.denote_join, sup_comm]
          exact congrArg₂ (· ⊔ ·) ihl hdr
        · simp only [hl, hr, hI, ↓reduceIte, Option.some.injEq] at h; subst h
          rw [Pidgin.denote_comp_apply, Pidgin.denote_app, Pidgin.denote_J_apply,
            Pidgin.denote_join, hdr, ihl, sup_comm]
      | some ra =>
        have ihr := denote_tryAbstract_some ha.2 hr env x
        by_cases hI : la = .I
        · subst hI
          rw [Pidgin.denote_I_apply] at ihl
          by_cases hJ : ra = .I
          · subst hJ
            simp only [hl, hr, ↓reduceIte, Option.some.injEq] at h; subst h
            rw [Pidgin.denote_I_apply] at ihr
            rw [Pidgin.denote_I_apply, Pidgin.denote_join, ← ihl, ← ihr, sup_idem]
          · simp only [hl, hr, hJ, ↓reduceIte, Option.some.injEq] at h; subst h
            rw [Pidgin.denote_subs_apply, Pidgin.denote_J_apply, Pidgin.denote_join, ihr]
            exact congrArg (· ⊔ _) ihl
        · by_cases hJ : ra = .I
          · subst hJ
            simp only [hl, hr, hI, ↓reduceIte, Option.some.injEq] at h; subst h
            rw [Pidgin.denote_I_apply] at ihr
            rw [Pidgin.denote_subs_apply, Pidgin.denote_J_apply, Pidgin.denote_join, ihl, sup_comm]
            exact congrArg (_ ⊔ ·) ihr
          · simp only [hl, hr, hI, hJ, ↓reduceIte, Option.some.injEq] at h; subst h
            rw [Pidgin.denote_join, sup_app, Pidgin.denote_join]
            exact congrArg₂ (· ⊔ ·) ihl ihr

theorem absFree_tryAbstract {n : Nat} :
    ∀ {p : Pidgin (n + 1)} {q : Pidgin n}, p.absFree → tryAbstract p = some q → q.absFree
  | .var v, q, _, h => by
    revert h
    refine Fin.cases ?_ (fun _ h => ?_) v
    · intro h; simp only [tryAbstract, ↓reduceIte, Option.some.injEq] at h; subst h; trivial
    · simp [tryAbstract, Fin.succ_ne_zero] at h
  | .top, _, _, h | .bot, _, _, h | .I, _, _, h | .K, _, _, h | .B, _, _, h | .C, _, _, h
  | .W, _, _, h | .S, _, _, h | .J, _, _, h => by simp [tryAbstract] at h
  | .abs _, _, ha, _ => ha.elim
  | .app l r, q, ha, h => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l <;> cases hr : tryAbstract r
    · simp [hl, hr] at h
    · rename_i ra
      have ih := absFree_tryAbstract ha.2 hr
      cases ra with
      | I => simp only [hl, hr, Option.some.injEq] at h; subst h; exact Pidgin.absFree_dropZero ha.1
      | _ => simp only [hl, hr, Option.some.injEq] at h; subst h; exact ⟨Pidgin.absFree_dropZero ha.1, ih⟩
    · rename_i la
      have ih := absFree_tryAbstract ha.1 hl
      simp only [hl, hr, Option.some.injEq] at h; subst h
      exact ⟨ih, Pidgin.absFree_dropZero ha.2⟩
    · rename_i la ra
      have ihl := absFree_tryAbstract ha.1 hl
      have ihr := absFree_tryAbstract ha.2 hr
      cases ra with
      | I => simp only [hl, hr, Option.some.injEq] at h; subst h; exact ⟨trivial, ihl⟩
      | _ => simp only [hl, hr, Option.some.injEq] at h; subst h; exact ⟨ihl, ihr⟩
  | .comp l r, q, ha, h | .tran l r, q, ha, h | .subs l r, q, ha, h => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l <;> cases hr : tryAbstract r
    · simp [hl, hr] at h
    · rename_i ra
      have ih := absFree_tryAbstract ha.2 hr
      cases ra with
      | I => simp only [hl, hr, Option.some.injEq] at h; subst h; exact ⟨trivial, Pidgin.absFree_dropZero ha.1⟩
      | _ => simp only [hl, hr, Option.some.injEq] at h; subst h; exact ⟨⟨trivial, Pidgin.absFree_dropZero ha.1⟩, ih⟩
    · rename_i la
      have ihl := absFree_tryAbstract ha.1 hl
      have hlca : (compOpt .B la).absFree := absFree_compOpt trivial ihl
      have hlta : (compOpt .C la).absFree := absFree_compOpt trivial ihl
      have hlsa : (compOpt .S la).absFree := absFree_compOpt trivial ihl
      simp only [hl, hr, Option.some.injEq] at h; subst h
      first
      | exact ⟨hlca, Pidgin.absFree_dropZero ha.2⟩
      | exact ⟨hlta, Pidgin.absFree_dropZero ha.2⟩
      | exact ⟨hlsa, Pidgin.absFree_dropZero ha.2⟩
    · rename_i la ra
      have ihl := absFree_tryAbstract ha.1 hl
      have ihr := absFree_tryAbstract ha.2 hr
      have hlca : (compOpt .B la).absFree := absFree_compOpt trivial ihl
      have hlta : (compOpt .C la).absFree := absFree_compOpt trivial ihl
      have hlsa : (compOpt .S la).absFree := absFree_compOpt trivial ihl
      cases ra with
      | I =>
        simp only [hl, hr, Option.some.injEq] at h; subst h
        first | exact ⟨trivial, hlca⟩ | exact ⟨trivial, hlta⟩ | exact ⟨trivial, hlsa⟩
      | _ =>
        simp only [hl, hr, Option.some.injEq] at h; subst h
        first | exact ⟨hlca, ihr⟩ | exact ⟨hlta, ihr⟩ | exact ⟨hlsa, ihr⟩
  | .join l r, q, ha, h => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l <;> cases hr : tryAbstract r
    · simp [hl, hr] at h
    · rename_i ra
      have ihr := absFree_tryAbstract ha.2 hr
      by_cases hJ : ra = .I
      · simp only [hl, hr, hJ, ↓reduceIte, Option.some.injEq] at h; subst h
        exact ⟨trivial, Pidgin.absFree_dropZero ha.1⟩
      · simp only [hl, hr, hJ, ↓reduceIte, Option.some.injEq] at h; subst h
        exact ⟨⟨trivial, Pidgin.absFree_dropZero ha.1⟩, ihr⟩
    · rename_i la
      have ihl := absFree_tryAbstract ha.1 hl
      by_cases hI : la = .I
      · simp only [hl, hr, hI, ↓reduceIte, Option.some.injEq] at h; subst h
        exact ⟨trivial, Pidgin.absFree_dropZero ha.2⟩
      · simp only [hl, hr, hI, ↓reduceIte, Option.some.injEq] at h; subst h
        exact ⟨⟨trivial, Pidgin.absFree_dropZero ha.2⟩, ihl⟩
    · rename_i la ra
      have ihl := absFree_tryAbstract ha.1 hl
      have ihr := absFree_tryAbstract ha.2 hr
      by_cases hI : la = .I <;> by_cases hJ : ra = .I
      · simp only [hl, hr, hI, hJ, ↓reduceIte, Option.some.injEq] at h; subst h; trivial
      · simp only [hl, hr, hI, hJ, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨trivial, ihr⟩
      · simp only [hl, hr, hI, hJ, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨trivial, ihl⟩
      · simp only [hl, hr, hI, hJ, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨ihl, ihr⟩

theorem absFree_abstract {n : Nat} {p : Pidgin (n + 1)} (ha : p.absFree) :
    (abstract p).absFree := by
  unfold abstract
  cases h : tryAbstract p with
  | some q => exact absFree_tryAbstract ha h
  | none =>
    cases p <;> first | exact trivial | exact ⟨trivial, Pidgin.absFree_dropZero ha⟩

theorem absFree_convert {n : Nat} (p : Pidgin n) : (convert p).absFree := by
  induction p with
  | abs body ih => exact absFree_abstract ih
  | app _ _ ihl ihr | comp _ _ ihl ihr | tran _ _ ihl ihr | subs _ _ ihl ihr | join _ _ ihl ihr =>
    exact ⟨ihl, ihr⟩
  | top | bot | I | K | B | C | W | S | J | var _ => trivial

theorem denote_abstract {n : Nat} {p : Pidgin (n + 1)} (ha : p.absFree) (env : Fin n → Behavior) :
    Pidgin.denote env (abstract p) = Pidgin.denote env (.abs p) := by
  apply Observation.Behavior.ext; intro x
  rw [Pidgin.denote_abs_apply]
  unfold abstract
  cases h : tryAbstract p with
  | some q => exact denote_tryAbstract_some ha h env x
  | none =>
    have hv := varCount_zero_of_tryAbstract_none ha h
    have hd := Pidgin.denote_dropZero_of_varCount_zero ha hv env x
    cases p with
    | top => rw [Pidgin.denote_top, top_apply, Pidgin.denote_top]
    | bot => rw [Pidgin.denote_bot, bot_apply, Pidgin.denote_bot]
    | _ => rw [Pidgin.denote_app, Pidgin.denote_K_apply, hd]

theorem denote_convert {n : Nat} (env : Fin n → Behavior) (p : Pidgin n) :
    Pidgin.denote env (convert p) = Pidgin.denote env p := by
  induction p with
  | top | bot | I | K | B | C | W | S | J | var _ => rfl
  | abs body ih =>
    rw [convert, denote_abstract (absFree_convert body)]
    apply Observation.Behavior.ext; intro x
    rw [Pidgin.denote_abs_apply, Pidgin.denote_abs_apply, ih]
  | app f a ihf iha => exact congrArg₂ Behavior.app (ihf env) (iha env)
  | comp f g ihf ihg =>
    apply Observation.Behavior.ext; intro x
    rw [convert, Pidgin.denote_comp_apply, Pidgin.denote_comp_apply, ihf env, ihg env]
  | tran f g ihf ihg =>
    apply Observation.Behavior.ext; intro x
    rw [convert, Pidgin.denote_tran_apply, Pidgin.denote_tran_apply, ihf env, ihg env]
  | subs f g ihf ihg =>
    apply Observation.Behavior.ext; intro x
    rw [convert, Pidgin.denote_subs_apply, Pidgin.denote_subs_apply, ihf env, ihg env]
  | join a b iha ihb =>
    rw [convert, Pidgin.denote_join, Pidgin.denote_join, iha env, ihb env]

/-- Contextual denotation of a readback `Value`. -/
def Value.denote {n : Nat} (env : Fin n → Behavior) : Value n → Behavior
  | .term t => LambdaKappa.denote env t
  | .combI => Pidgin.denote env .I
  | .combK0 => Pidgin.denote env .K
  | .combK1 x => Behavior.app (Pidgin.denote env .K) (Value.denote env x)
  | .combB0 => Pidgin.denote env .B
  | .combB1 x => Behavior.app (Pidgin.denote env .B) (Value.denote env x)
  | .combB2 x y => Behavior.app (Behavior.app (Pidgin.denote env .B) (Value.denote env x)) (Value.denote env y)
  | .combC0 => Pidgin.denote env .C
  | .combC1 x => Behavior.app (Pidgin.denote env .C) (Value.denote env x)
  | .combC2 x y => Behavior.app (Behavior.app (Pidgin.denote env .C) (Value.denote env x)) (Value.denote env y)
  | .combW0 => Pidgin.denote env .W
  | .combW1 x => Behavior.app (Pidgin.denote env .W) (Value.denote env x)
  | .combS0 => Pidgin.denote env .S
  | .combS1 x => Behavior.app (Pidgin.denote env .S) (Value.denote env x)
  | .combS2 x y => Behavior.app (Behavior.app (Pidgin.denote env .S) (Value.denote env x)) (Value.denote env y)
  | .combJ0 => Pidgin.denote env .J
  | .combJ1 x => Behavior.app (Pidgin.denote env .J) (Value.denote env x)

theorem Value.denote_rename {n m : Nat} (ρ : Fin n → Fin m) (env : Fin m → Behavior) (v : Value n) :
    Value.denote env (v.rename ρ) = Value.denote (fun i => env (ρ i)) v := by
  induction v with
  | term t => exact LambdaKappa.denote_rename t ρ env
  | combI => exact Pidgin.denote_rename .I ρ env
  | combK0 => exact Pidgin.denote_rename .K ρ env
  | combB0 => exact Pidgin.denote_rename .B ρ env
  | combC0 => exact Pidgin.denote_rename .C ρ env
  | combW0 => exact Pidgin.denote_rename .W ρ env
  | combS0 => exact Pidgin.denote_rename .S ρ env
  | combJ0 => exact Pidgin.denote_rename .J ρ env
  | combK1 _ ih => exact congrArg₂ Behavior.app (Pidgin.denote_rename .K ρ env) ih
  | combB1 _ ih => exact congrArg₂ Behavior.app (Pidgin.denote_rename .B ρ env) ih
  | combC1 _ ih => exact congrArg₂ Behavior.app (Pidgin.denote_rename .C ρ env) ih
  | combW1 _ ih => exact congrArg₂ Behavior.app (Pidgin.denote_rename .W ρ env) ih
  | combS1 _ ih => exact congrArg₂ Behavior.app (Pidgin.denote_rename .S ρ env) ih
  | combJ1 _ ih => exact congrArg₂ Behavior.app (Pidgin.denote_rename .J ρ env) ih
  | combB2 _ _ ihx ihy =>
    exact congrArg₂ Behavior.app (congrArg₂ Behavior.app (Pidgin.denote_rename .B ρ env) ihx) ihy
  | combC2 _ _ ihx ihy =>
    exact congrArg₂ Behavior.app (congrArg₂ Behavior.app (Pidgin.denote_rename .C ρ env) ihx) ihy
  | combS2 _ _ ihx ihy =>
    exact congrArg₂ Behavior.app (congrArg₂ Behavior.app (Pidgin.denote_rename .S ρ env) ihx) ihy

private theorem denote_apply_reify_aux (k : Nat) :
    (∀ {n : Nat} (env : Fin n → Behavior) (f a : Value n),
      2 * (f.combWeight + a.combWeight) + 1 ≤ k →
      Value.denote env (apply f a) = Behavior.app (Value.denote env f) (Value.denote env a)) ∧
    (∀ {n : Nat} (env : Fin n → Behavior) (v : Value n),
      2 * v.combWeight ≤ k →
      LambdaKappa.denote env (reify v) = Value.denote env v) := by
  induction k with
  | zero =>
    constructor
    · intro _ _ _ _ hk; omega
    · intro n env v hk
      cases v with
      | term t => simp [Value.denote]
      | _ => simp [Value.combWeight] at hk; try omega
  | succ k ih =>
    obtain ⟨ihA, ihR⟩ := ih
    have hA : ∀ {n : Nat} (env : Fin n → Behavior) (f a : Value n),
        2 * (f.combWeight + a.combWeight) + 1 ≤ k + 1 →
        Value.denote env (apply f a) = Behavior.app (Value.denote env f) (Value.denote env a) := by
      intro n env f a hk
      cases f with
      | term t =>
        simp only [apply_term, Value.denote]
        exact congrArg (Behavior.app (LambdaKappa.denote env t))
          (ihR env a (by simp [Value.combWeight] at hk ⊢; omega))
      | combK0 | combB0 | combB1 _ | combC0 | combC1 _ | combW0 | combS0 | combS1 _ | combJ0 =>
        simp [Value.denote]
      | combI =>
        cases ha : a.asVar? with
        | some v =>
          obtain rfl := Value.eq_term_var_of_asVar?_eq_some ha
          simp [Value.denote]
        | none =>
          rw [apply_of_missing_one_nonvar rfl ha]
          simp only [Value.denote]
          exact congrArg₂ Behavior.app
            (ihR env .combI (by simp [Value.combWeight] at hk ⊢; omega))
            (ihR env a (by simp [Value.combWeight] at hk ⊢; omega))
      | combK1 x =>
        cases ha : a.asVar? with
        | some v =>
          obtain rfl := Value.eq_term_var_of_asVar?_eq_some ha
          simp [Value.denote]
        | none =>
          rw [apply_of_missing_one_nonvar rfl ha]
          simp only [Value.denote]
          exact congrArg₂ Behavior.app
            (ihR env (.combK1 x) (by simp [Value.combWeight] at hk ⊢; omega))
            (ihR env a (by simp [Value.combWeight] at hk ⊢; omega))
      | combB2 x y =>
        cases ha : a.asVar? with
        | some v =>
          obtain rfl := Value.eq_term_var_of_asVar?_eq_some ha
          have h1 := ihA env y (.term (.var v)) (by simp [Value.combWeight] at hk ⊢; omega)
          have hw1 := combWeight_apply_le y (.term (.var v))
          have h2 := ihA env x (apply y (.term (.var v))) (by simp [Value.combWeight] at hk hw1 ⊢; omega)
          rw [apply_combB2_var, h2, h1]; simp [Value.denote]
        | none =>
          rw [apply_of_missing_one_nonvar rfl ha]
          simp only [Value.denote]
          exact congrArg₂ Behavior.app
            (ihR env (.combB2 x y) (by simp [Value.combWeight] at hk ⊢; omega))
            (ihR env a (by simp [Value.combWeight] at hk ⊢; omega))
      | combC2 x y =>
        cases ha : a.asVar? with
        | some v =>
          obtain rfl := Value.eq_term_var_of_asVar?_eq_some ha
          have h1 := ihA env x (.term (.var v)) (by simp [Value.combWeight] at hk ⊢; omega)
          have hw1 := combWeight_apply_le x (.term (.var v))
          have h2 := ihA env (apply x (.term (.var v))) y (by simp [Value.combWeight] at hk hw1 ⊢; omega)
          rw [apply_combC2_var, h2, h1]; simp [Value.denote]
        | none =>
          rw [apply_of_missing_one_nonvar rfl ha]
          simp only [Value.denote]
          exact congrArg₂ Behavior.app
            (ihR env (.combC2 x y) (by simp [Value.combWeight] at hk ⊢; omega))
            (ihR env a (by simp [Value.combWeight] at hk ⊢; omega))
      | combW1 x =>
        cases ha : a.asVar? with
        | some v =>
          obtain rfl := Value.eq_term_var_of_asVar?_eq_some ha
          have h1 := ihA env x (.term (.var v)) (by simp [Value.combWeight] at hk ⊢; omega)
          have hw1 := combWeight_apply_le x (.term (.var v))
          have h2 := ihA env (apply x (.term (.var v))) (.term (.var v)) (by simp [Value.combWeight] at hk hw1 ⊢; omega)
          rw [apply_combW1_var, h2, h1]; simp [Value.denote]
        | none =>
          rw [apply_of_missing_one_nonvar rfl ha]
          simp only [Value.denote]
          exact congrArg₂ Behavior.app
            (ihR env (.combW1 x) (by simp [Value.combWeight] at hk ⊢; omega))
            (ihR env a (by simp [Value.combWeight] at hk ⊢; omega))
      | combS2 x y =>
        cases ha : a.asVar? with
        | some v =>
          obtain rfl := Value.eq_term_var_of_asVar?_eq_some ha
          have h1 := ihA env x (.term (.var v)) (by simp [Value.combWeight] at hk ⊢; omega)
          have h2 := ihA env y (.term (.var v)) (by simp [Value.combWeight] at hk ⊢; omega)
          have hw1 := combWeight_apply_le x (.term (.var v))
          have hw2 := combWeight_apply_le y (.term (.var v))
          have h3 := ihA env (apply x (.term (.var v))) (apply y (.term (.var v)))
            (by simp [Value.combWeight] at hk hw1 hw2 ⊢; omega)
          rw [apply_combS2_var, h3, h1, h2]; simp [Value.denote]
        | none =>
          rw [apply_of_missing_one_nonvar rfl ha]
          simp only [Value.denote]
          exact congrArg₂ Behavior.app
            (ihR env (.combS2 x y) (by simp [Value.combWeight] at hk ⊢; omega))
            (ihR env a (by simp [Value.combWeight] at hk ⊢; omega))
      | combJ1 x =>
        cases ha : a.asVar? with
        | some v =>
          obtain rfl := Value.eq_term_var_of_asVar?_eq_some ha
          rw [apply_combJ1_var]
          simp only [Value.denote, denote_joinConstants, denote_join, Pidgin.denote_J_apply]
          exact congrArg (· ⊔ env v) (ihR env x (by simp [Value.combWeight] at hk ⊢; omega))
        | none =>
          rw [apply_of_missing_one_nonvar rfl ha]
          simp only [Value.denote]
          exact congrArg₂ Behavior.app
            (ihR env (.combJ1 x) (by simp [Value.combWeight] at hk ⊢; omega))
            (ihR env a (by simp [Value.combWeight] at hk ⊢; omega))
    have hR : ∀ {n : Nat} (env : Fin n → Behavior) (v : Value n),
        2 * v.combWeight ≤ k + 1 →
        LambdaKappa.denote env (reify v) = Value.denote env v := by
      intro n env v hk
      cases v with
      | term t => simp [Value.denote]
      | combI =>
        apply Observation.Behavior.ext; intro a
        rw [reify_combI, denote_eagerLam, denote_lam_apply, Value.denote, Pidgin.denote_I_apply]; rfl
      | combK0 =>
        apply Observation.Behavior.ext; intro a; apply Observation.Behavior.ext; intro b
        rw [reify_combK0, denote_eagerLam, denote_lam_apply, denote_eagerLam, denote_lam_apply,
          Value.denote, Pidgin.denote_K_apply]; rfl
      | combK1 x =>
        apply Observation.Behavior.ext; intro a
        rw [reify_combK1, denote_eagerLam, denote_lam_apply, Value.denote, Pidgin.denote_K_apply,
          ihR (Fin.cases a env) (x.rename Fin.succ) (by simp [Value.combWeight] at hk ⊢; omega),
          Value.denote_rename]
        rfl
      | combB0 =>
        apply Observation.Behavior.ext; intro a; apply Observation.Behavior.ext; intro b
        apply Observation.Behavior.ext; intro c
        rw [reify_combB0, denote_eagerLam, denote_lam_apply, denote_eagerLam, denote_lam_apply,
          denote_eagerLam, denote_lam_apply, Value.denote, Pidgin.denote_B_apply]
        simp only [apply_term, reify_term]; rfl
      | combB1 x =>
        apply Observation.Behavior.ext; intro b; apply Observation.Behavior.ext; intro c
        rw [reify_combB1, denote_eagerLam, denote_lam_apply, denote_eagerLam, denote_lam_apply,
          Value.denote, Pidgin.denote_B_apply]
        have hw := combWeight_apply_le (x.rename (Fin.succ ∘ Fin.succ))
          (apply (.term (.var 1)) (.term (.var 0)))
        rw [ihR _ _ (by simp [Value.combWeight] at hk hw ⊢; omega),
          ihA _ _ _ (by simp [Value.combWeight] at hk ⊢; omega),
          Value.denote_rename]
        simp only [apply_term, reify_term, Value.denote]; rfl
      | combB2 x y =>
        apply Observation.Behavior.ext; intro c
        rw [reify_combB2, denote_eagerLam, denote_lam_apply, Value.denote, Pidgin.denote_B_apply]
        have hw1 := combWeight_apply_le (y.rename Fin.succ) (.term (.var 0))
        have hw2 := combWeight_apply_le (x.rename Fin.succ) (apply (y.rename Fin.succ) (.term (.var 0)))
        rw [ihR _ _ (by simp [Value.combWeight] at hk hw1 hw2 ⊢; omega),
          ihA _ _ _ (by simp [Value.combWeight] at hk hw1 ⊢; omega),
          ihA _ _ _ (by simp [Value.combWeight] at hk ⊢; omega),
          Value.denote_rename, Value.denote_rename]; rfl
      | combC0 =>
        apply Observation.Behavior.ext; intro a; apply Observation.Behavior.ext; intro b
        apply Observation.Behavior.ext; intro c
        rw [reify_combC0, denote_eagerLam, denote_lam_apply, denote_eagerLam, denote_lam_apply,
          denote_eagerLam, denote_lam_apply, Value.denote, Pidgin.denote_C_apply]
        simp only [apply_term, reify_term]; rfl
      | combC1 x =>
        apply Observation.Behavior.ext; intro b; apply Observation.Behavior.ext; intro c
        rw [reify_combC1, denote_eagerLam, denote_lam_apply, denote_eagerLam, denote_lam_apply,
          Value.denote, Pidgin.denote_C_apply]
        have hw1 := combWeight_apply_le (x.rename (Fin.succ ∘ Fin.succ)) (.term (.var 0))
        have hw2 := combWeight_apply_le (apply (x.rename (Fin.succ ∘ Fin.succ)) (.term (.var 0))) (.term (.var 1))
        rw [ihR _ _ (by simp [Value.combWeight] at hk hw1 hw2 ⊢; omega),
          ihA _ _ _ (by simp [Value.combWeight] at hk hw1 ⊢; omega),
          ihA _ _ _ (by simp [Value.combWeight] at hk ⊢; omega),
          Value.denote_rename]; rfl
      | combC2 x y =>
        apply Observation.Behavior.ext; intro c
        rw [reify_combC2, denote_eagerLam, denote_lam_apply, Value.denote, Pidgin.denote_C_apply]
        have hw1 := combWeight_apply_le (x.rename Fin.succ) (.term (.var 0))
        have hw2 := combWeight_apply_le (apply (x.rename Fin.succ) (.term (.var 0))) (y.rename Fin.succ)
        rw [ihR _ _ (by simp [Value.combWeight] at hk hw1 hw2 ⊢; omega),
          ihA _ _ _ (by simp [Value.combWeight] at hk hw1 ⊢; omega),
          ihA _ _ _ (by simp [Value.combWeight] at hk ⊢; omega),
          Value.denote_rename, Value.denote_rename]; rfl
      | combW0 =>
        apply Observation.Behavior.ext; intro a; apply Observation.Behavior.ext; intro b
        rw [reify_combW0, denote_eagerLam, denote_lam_apply, denote_eagerLam, denote_lam_apply,
          Value.denote, Pidgin.denote_W_apply]
        simp only [apply_term, reify_term]; rfl
      | combW1 x =>
        apply Observation.Behavior.ext; intro b
        rw [reify_combW1, denote_eagerLam, denote_lam_apply, Value.denote, Pidgin.denote_W_apply]
        have hw1 := combWeight_apply_le (x.rename Fin.succ) (.term (.var 0))
        have hw2 := combWeight_apply_le (apply (x.rename Fin.succ) (.term (.var 0))) (.term (.var 0))
        rw [ihR _ _ (by simp [Value.combWeight] at hk hw1 hw2 ⊢; omega),
          ihA _ _ _ (by simp [Value.combWeight] at hk hw1 ⊢; omega),
          ihA _ _ _ (by simp [Value.combWeight] at hk ⊢; omega),
          Value.denote_rename]; rfl
      | combS0 =>
        apply Observation.Behavior.ext; intro a; apply Observation.Behavior.ext; intro b
        apply Observation.Behavior.ext; intro c
        rw [reify_combS0, denote_eagerLam, denote_lam_apply, denote_eagerLam, denote_lam_apply,
          denote_eagerLam, denote_lam_apply, Value.denote, Pidgin.denote_S_apply]
        simp only [apply_term, reify_term]; rfl
      | combS1 x =>
        apply Observation.Behavior.ext; intro b; apply Observation.Behavior.ext; intro c
        rw [reify_combS1, denote_eagerLam, denote_lam_apply, denote_eagerLam, denote_lam_apply,
          Value.denote, Pidgin.denote_S_apply]
        have hw1 := combWeight_apply_le (x.rename (Fin.succ ∘ Fin.succ)) (.term (.var 0))
        have hw3 := combWeight_apply_le (apply (x.rename (Fin.succ ∘ Fin.succ)) (.term (.var 0)))
          (apply (.term (.var 1)) (.term (.var 0)))
        rw [ihR _ _ (by simp [Value.combWeight] at hk hw1 hw3 ⊢; omega),
          ihA _ _ _ (by simp [Value.combWeight] at hk hw1 ⊢; omega),
          ihA _ _ _ (by simp [Value.combWeight] at hk ⊢; omega),
          Value.denote_rename]
        simp only [apply_term, reify_term, Value.denote]; rfl
      | combS2 x y =>
        apply Observation.Behavior.ext; intro c
        rw [reify_combS2, denote_eagerLam, denote_lam_apply, Value.denote, Pidgin.denote_S_apply]
        have hw1 := combWeight_apply_le (x.rename Fin.succ) (.term (.var 0))
        have hw2 := combWeight_apply_le (y.rename Fin.succ) (.term (.var 0))
        have hw3 := combWeight_apply_le (apply (x.rename Fin.succ) (.term (.var 0)))
          (apply (y.rename Fin.succ) (.term (.var 0)))
        rw [ihR _ _ (by simp [Value.combWeight] at hk hw1 hw2 hw3 ⊢; omega),
          ihA _ _ _ (by simp [Value.combWeight] at hk hw1 hw2 ⊢; omega),
          ihA _ _ _ (by simp [Value.combWeight] at hk ⊢; omega),
          ihA _ _ _ (by simp [Value.combWeight] at hk ⊢; omega),
          Value.denote_rename, Value.denote_rename]; rfl
      | combJ0 =>
        apply Observation.Behavior.ext; intro a; apply Observation.Behavior.ext; intro b
        rw [reify_combJ0, denote_eagerLam, denote_lam_apply, denote_eagerLam, denote_lam_apply,
          denote_joinConstants, denote_join, Value.denote, Pidgin.denote_J_apply]; rfl
      | combJ1 x =>
        apply Observation.Behavior.ext; intro b
        rw [reify_combJ1, denote_eagerLam, denote_lam_apply, denote_joinConstants, denote_join,
          Value.denote, Pidgin.denote_J_apply,
          ihR (Fin.cases b env) (x.rename Fin.succ) (by simp [Value.combWeight] at hk ⊢; omega),
          Value.denote_rename]; rfl
    exact ⟨hA, hR⟩

theorem denote_apply {n : Nat} (env : Fin n → Behavior) (f a : Value n) :
    Value.denote env (apply f a) = Behavior.app (Value.denote env f) (Value.denote env a) :=
  (denote_apply_reify_aux _).1 env f a le_rfl

theorem denote_reify {n : Nat} (env : Fin n → Behavior) (v : Value n) :
    LambdaKappa.denote env (reify v) = Value.denote env v :=
  (denote_apply_reify_aux _).2 env v le_rfl

theorem denote_eval {n : Nat} (env : Fin n → Behavior) (p : Pidgin n) :
    Value.denote env (eval p) = Pidgin.denote env p := by
  induction p with
  | var | top | bot | I | K | B | C | W | S | J => rfl
  | abs body ih =>
    apply Observation.Behavior.ext; intro x
    rw [eval, Value.denote, denote_eagerLam, denote_lam_apply, denote_reify, ih,
      Pidgin.denote_abs_apply]
  | app lhs rhs ihl ihr =>
    rw [eval, denote_apply, ihl, ihr]; rfl
  | comp lhs rhs ihl ihr =>
    rw [eval, Value.denote, ihl, ihr]; rfl
  | tran lhs rhs ihl ihr =>
    rw [eval, Value.denote, ihl, ihr]; rfl
  | subs lhs rhs ihl ihr =>
    rw [eval, Value.denote, ihl, ihr]; rfl
  | join lhs rhs ihl ihr =>
    rw [eval, Value.denote, denote_joinConstants, denote_join, denote_reify, denote_reify,
      ihl, ihr, Pidgin.denote_join]

theorem denote_toTerm {n : Nat} (env : Fin n → Behavior) (p : Pidgin n) :
    LambdaKappa.denote env (toTerm p) = Pidgin.denote env p :=
  (denote_reify env (eval p)).trans (denote_eval env p)

theorem denote_roundtrip {n : Nat} (env : Fin n → Behavior) (t : LambdaKappa n) :
    LambdaKappa.denote env (toTerm (convert (toPidgin t))) = LambdaKappa.denote env t := by
  rw [denote_toTerm, denote_convert, denote_toPidgin]

/-! ### Exact 1:1 round-trip on eager-affine normal forms -/

/-- Structural characterization of eager-affine normal forms for a copy policy. -/
def IsEagerNormal (copy : {n : Nat} → LambdaKappa n → Bool) :
    {n : Nat} → LambdaKappa n → Prop
  | _, .var _ | _, .bot | _, .top => True
  | _, .kon b => IsEagerNormal copy b ∧
      match b with | .bot | .top | .join .. => False | _ => True
  | _, .lam b => IsEagerNormal copy b ∧ varCount 0 b ≠ 0 ∧
      match b with
      | .join .. => False
      | .app f (.var v) => ¬ (v = 0 ∧ varCount 0 f = 0)
      | _ => True
  | _, .join a b => IsEagerNormal copy a ∧ IsEagerNormal copy b ∧
      a ≠ .bot ∧ a ≠ .top ∧ b ≠ .bot ∧ b ≠ .top
  | _, .app f a => IsEagerNormal copy f ∧ IsEagerNormal copy a ∧
      eagerAppRoot copy f a = none

/-- Every structural eager normal form is a fixed point of `EagerBuild`. -/
theorem IsEagerNormal.eagerBuild {copy : {n : Nat} → LambdaKappa n → Bool}
    {n : Nat} {t : LambdaKappa n} (hn : IsEagerNormal copy t) :
    EagerBuild copy t t := by
  induction t with
  | var v => exact .var v
  | bot => exact .bot
  | top => exact .top
  | kon b ih =>
    have hk : eagerKon b = .kon b := by
      cases b with
      | bot | top | join _ _ => exact hn.2.elim
      | var _ | app _ _ | lam _ | kon _ => rfl
    conv_rhs => rw [← hk]
    exact .kon (ih hn.1)
  | lam b ih =>
    have hl : eagerLam b = .lam b := by
      rw [eagerLam.eq_def, ite_eq_right hn.2.1]
      cases b with
      | join _ _ => exact hn.2.2.elim
      | app f a =>
        cases a with
        | var v => exact ite_eq_right hn.2.2
        | bot | top | app _ _ | join _ _ | lam _ | kon _ => rfl
      | var _ | bot | top | lam _ | kon _ => rfl
    conv_rhs => rw [← hl]
    exact .lam (ih hn.1)
  | join a b iha ihb =>
    have hj : joinConstants a b = .join a b := by
      cases a <;> cases b <;> first
        | rfl
        | exact (hn.2.2.1 rfl).elim
        | exact (hn.2.2.2.1 rfl).elim
        | exact (hn.2.2.2.2.1 rfl).elim
        | exact (hn.2.2.2.2.2 rfl).elim
    conv_rhs => rw [← hj]
    exact .join (iha hn.1) (ihb hn.2.1)
  | app f a ihf iha =>
    exact .appKeep (ihf hn.1) (iha hn.2.1) hn.2.2

private theorem isEagerNormal_joinConstants {copy : {n : Nat} → LambdaKappa n → Bool}
    {n : Nat} {a b : LambdaKappa n}
    (ha : IsEagerNormal copy a) (hb : IsEagerNormal copy b) :
    IsEagerNormal copy (joinConstants a b) := by
  cases a <;> cases b <;> first
    | exact ha
    | exact hb
    | exact ⟨ha, hb, (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩

private theorem isEagerNormal_eagerKon {copy : {n : Nat} → LambdaKappa n → Bool}
    {n : Nat} {b : LambdaKappa n} (hb : IsEagerNormal copy b) :
    IsEagerNormal copy (eagerKon b) := by
  induction b with
  | bot | top => trivial
  | join x y ihx ihy => exact isEagerNormal_joinConstants (ihx hb.1) (ihy hb.2.1)
  | var _ | app _ _ | lam _ | kon _ => exact ⟨hb, trivial⟩

private theorem atomsOnly_subst_of_varCount_zero {n m : Nat} (σ : Fin n → LambdaKappa m)
    (t : LambdaKappa n) (h : ∀ v, 0 < varCount v t → ∃ w, σ v = .var w) :
    atomsOnly (t.subst σ) = atomsOnly t := by
  cases t with
  | var v =>
    obtain ⟨w, hw⟩ := h v (by simp [varCount])
    simp [LambdaKappa.subst, hw, atomsOnly]
  | bot | top | app _ _ | join _ _ | lam _ | kon _ => rfl

private theorem isConst_subst_of_varCount_zero {n m : Nat} (σ : Fin n → LambdaKappa m)
    (t : LambdaKappa n) (h : ∀ v, 0 < varCount v t → ∃ w, σ v = .var w) :
    isConst (t.subst σ) = isConst t := by
  induction t with
  | var v =>
    obtain ⟨w, hw⟩ := h v (by simp [varCount])
    simp [LambdaKappa.subst, hw, isConst]
  | bot | top | app _ _ | lam _ | kon _ => rfl
  | join a b iha ihb =>
    simp only [LambdaKappa.subst, isConst]
    rw [iha σ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_add_right ..))),
      ihb σ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_add_left ..)))]

private theorem varCount_subst_liftSub {n m : Nat} (σ : Fin n → LambdaKappa m)
    (b : LambdaKappa (n + 1)) :
    varCount 0 (b.subst (liftSub σ)) = varCount 0 b := by
  have hgen : ∀ {n m : Nat} (σ : Fin n → LambdaKappa m) (w : Fin m)
      (h : ∀ v, varCount w (σ v) = 0) (b : LambdaKappa n),
      varCount w (b.subst σ) = 0 := by
    intro n m σ w h b
    induction b generalizing m with
    | var v => exact h v
    | bot | top => rfl
    | app f a ihf iha =>
      change varCount w (f.subst σ) + varCount w (a.subst σ) = 0
      rw [ihf σ w h, iha σ w h]
    | join a b iha ihb =>
      change varCount w (a.subst σ) + varCount w (b.subst σ) = 0
      rw [iha σ w h, ihb σ w h]
    | kon b ih => exact ih σ w h
    | lam b ih =>
      apply ih (liftSub σ) w.succ
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · simp [liftSub, varCount, Fin.succ_ne_zero]
      · simp only [liftSub, Fin.cases_succ]
        rw [varCount_rename_of_iff Fin.succ w w.succ (fun _ => Fin.succ_inj) (σ i)]
        exact h i
  have h0 : ∀ {n m : Nat} (σ : Fin n → LambdaKappa m) (v : Fin n) (w : Fin m)
      (h : ∀ i, varCount w (σ i) = if v = i then 1 else 0) (b : LambdaKappa n),
      varCount w (b.subst σ) = varCount v b := by
    intro n m σ v w h b
    induction b generalizing m with
    | var i => exact h i
    | bot | top => rfl
    | app f a ihf iha =>
      change varCount w (f.subst σ) + varCount w (a.subst σ) = varCount v f + varCount v a
      rw [ihf σ v w h, iha σ v w h]
    | join a b iha ihb =>
      change varCount w (a.subst σ) + varCount w (b.subst σ) = varCount v a + varCount v b
      rw [iha σ v w h, ihb σ v w h]
    | kon b ih => exact ih σ v w h
    | lam b ih =>
      apply ih (liftSub σ) v.succ w.succ
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [liftSub, varCount, Fin.succ_ne_zero]
      · simp only [liftSub, Fin.cases_succ]
        rw [varCount_rename_of_iff Fin.succ w w.succ (fun _ => Fin.succ_inj) (σ j), h j]
        simp [Fin.succ_inj]
  clear hgen
  apply h0 (liftSub σ) 0 0
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [liftSub, varCount]
  · simp only [liftSub, Fin.cases_succ, varCount_zero_rename_succ,
      Ne.symm (Fin.succ_ne_zero j), ↓reduceIte]

private theorem isEagerNormal_subst_atomsOnly {n m : Nat} (σ : Fin n → LambdaKappa m)
    (t : LambdaKappa n) (h : ∀ v, 0 < varCount v t → ∃ w, σ v = .var w)
    (hn : IsEagerNormal atomsOnly t) :
    IsEagerNormal atomsOnly (t.subst σ) := by
  induction t generalizing m with
  | var v =>
    obtain ⟨w, hw⟩ := h v (by simp [varCount])
    simp [LambdaKappa.subst, hw, IsEagerNormal]
  | bot | top => trivial
  | kon b ih =>
    refine ⟨ih σ h hn.1, ?_⟩
    cases b with
    | bot | top | join _ _ => exact hn.2.elim
    | var v =>
      obtain ⟨w, hw⟩ := h v (by simp [varCount])
      simp [LambdaKappa.subst, hw]
    | app _ _ | lam _ | kon _ => trivial
  | lam b ih =>
    have hlift : ∀ v, 0 < varCount v b → ∃ w, liftSub σ v = .var w := by
      intro v hv
      revert hv
      refine Fin.cases (fun _ => ⟨0, rfl⟩) (fun i hv => ?_) v
      obtain ⟨w, hw⟩ := h i hv
      exact ⟨w.succ, by simp [liftSub, hw, LambdaKappa.rename]⟩
    refine ⟨ih (liftSub σ) hlift hn.1, ?_, ?_⟩
    · rw [varCount_subst_liftSub]; exact hn.2.1
    · cases b with
      | join _ _ => exact hn.2.2.elim
      | var v =>
        obtain ⟨w, hw⟩ := hlift v (by simp [varCount])
        simp [LambdaKappa.subst, hw]
      | bot | top | lam _ | kon _ => trivial
      | app f a =>
        cases a with
        | var v =>
          have hne : ¬ (v = 0 ∧ varCount 0 f = 0) := hn.2.2
          revert h hne
          refine Fin.cases ?_ (fun i h _ => ?_) v
          · intro _ hne
            simp only [LambdaKappa.subst, liftSub, Fin.cases_zero, varCount_subst_liftSub]
            simpa using hne
          · obtain ⟨w, hw⟩ := h i (by simp [varCount])
            simp [LambdaKappa.subst, liftSub, hw, LambdaKappa.rename, Fin.succ_ne_zero]
        | bot | top | app _ _ | join _ _ | lam _ | kon _ => trivial
  | join a b iha ihb =>
    have ha' : ∀ v, 0 < varCount v a → ∃ w, σ v = .var w :=
      fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_add_right ..))
    have hb' : ∀ v, 0 < varCount v b → ∃ w, σ v = .var w :=
      fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_add_left ..))
    refine ⟨iha σ ha' hn.1, ihb σ hb' hn.2.1, ?_, ?_, ?_, ?_⟩
    · cases a with
      | var v => obtain ⟨w, hw⟩ := ha' v (by simp [varCount]); simp [LambdaKappa.subst, hw]
      | bot => exact (hn.2.2.1 rfl).elim
      | top | app _ _ | join _ _ | lam _ | kon _ => simp [LambdaKappa.subst]
    · cases a with
      | var v => obtain ⟨w, hw⟩ := ha' v (by simp [varCount]); simp [LambdaKappa.subst, hw]
      | top => exact (hn.2.2.2.1 rfl).elim
      | bot | app _ _ | join _ _ | lam _ | kon _ => simp [LambdaKappa.subst]
    · cases b with
      | var v => obtain ⟨w, hw⟩ := hb' v (by simp [varCount]); simp [LambdaKappa.subst, hw]
      | bot => exact (hn.2.2.2.2.1 rfl).elim
      | top | app _ _ | join _ _ | lam _ | kon _ => simp [LambdaKappa.subst]
    · cases b with
      | var v => obtain ⟨w, hw⟩ := hb' v (by simp [varCount]); simp [LambdaKappa.subst, hw]
      | top => exact (hn.2.2.2.2.2 rfl).elim
      | bot | app _ _ | join _ _ | lam _ | kon _ => simp [LambdaKappa.subst]
  | app f a ihf iha =>
    have hf' : ∀ v, 0 < varCount v f → ∃ w, σ v = .var w :=
      fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_add_right ..))
    have ha' : ∀ v, 0 < varCount v a → ∃ w, σ v = .var w :=
      fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_add_left ..))
    refine ⟨ihf σ hf' hn.1, iha σ ha' hn.2.1, ?_⟩
    have hroot := hn.2.2
    cases f with
    | bot | top | kon _ => cases hroot
    | var v =>
      obtain ⟨w, hw⟩ := hf' v (by simp [varCount])
      rw [LambdaKappa.subst, hw]; rfl
    | app _ _ => rfl
    | join l r =>
      have hl' : ∀ v, 0 < varCount v l → ∃ w, σ v = .var w :=
        fun v hv => hf' v (Nat.lt_of_lt_of_le hv (Nat.le_add_right ..))
      have hr' : ∀ v, 0 < varCount v r → ∃ w, σ v = .var w :=
        fun v hv => hf' v (Nat.lt_of_lt_of_le hv (Nat.le_add_left ..))
      simp only [eagerAppRoot, dite_eq_right_iff, Option.some_ne_none, imp_false] at hroot
      simp only [LambdaKappa.subst, eagerAppRoot, atomsOnly_subst_of_varCount_zero σ a ha',
        isConst_subst_of_varCount_zero σ l hl', isConst_subst_of_varCount_zero σ r hr',
        dite_eq_right_iff, Option.some_ne_none, imp_false]
      exact hroot
    | lam b =>
      simp only [eagerAppRoot] at hroot
      by_cases hc : varCount 0 b ≤ 1 ∨ atomsOnly a = true
      · rw [dite_eq_left hc] at hroot; cases hroot
      · rw [dite_eq_right hc] at hroot
        simp only [LambdaKappa.subst, eagerAppRoot, varCount_subst_liftSub,
          atomsOnly_subst_of_varCount_zero σ a ha', dite_eq_right hc]
        cases b with
        | kon _ => cases hroot
        | var v =>
          have hle : varCount 0 (LambdaKappa.var v) ≤ 1 := by
            simp only [varCount]; split <;> omega
          exact (hc (.inl hle)).elim
        | bot | top | join _ _ | lam _ => rfl
        | app l r =>
          dsimp only at hroot
          by_cases hr : varCount 0 r = 0
          · rw [dite_eq_left hr] at hroot; cases hroot
          · by_cases hl : varCount 0 l = 0
            · rw [dite_eq_right hr, dite_eq_left hl] at hroot; cases hroot
            · simp only [LambdaKappa.subst, varCount_subst_liftSub, dite_eq_right hr,
                dite_eq_right hl]

private theorem isEagerNormal_eagerLam_atomsOnly {n : Nat} {b : LambdaKappa (n + 1)}
    (hb : IsEagerNormal atomsOnly b) :
    IsEagerNormal atomsOnly (eagerLam b) := by
  rw [eagerLam.eq_def]
  split_ifs with hz
  · apply isEagerNormal_eagerKon
    apply isEagerNormal_subst_atomsOnly (Fin.cases .bot .var) b _ hb
    intro v hv
    revert hv
    refine Fin.cases (fun hv => (Nat.ne_of_gt hv hz).elim) (fun i _ => ⟨i, rfl⟩) v
  · cases b with
    | join x y =>
      exact isEagerNormal_joinConstants
        (isEagerNormal_eagerLam_atomsOnly hb.1)
        (isEagerNormal_eagerLam_atomsOnly hb.2.1)
    | app f a =>
      cases a with
      | var v =>
        dsimp only
        split_ifs with he
        · apply isEagerNormal_subst_atomsOnly (Fin.cases .bot .var) f _ hb.1
          intro u hu
          revert hu
          refine Fin.cases (fun hu => (Nat.ne_of_gt hu he.2).elim) (fun i _ => ⟨i, rfl⟩) u
        · exact ⟨hb, hz, he⟩
      | bot | top | app _ _ | join _ _ | lam _ | kon _ => exact ⟨hb, hz, trivial⟩
    | var _ | bot | top | lam _ | kon _ => exact ⟨hb, hz, trivial⟩

/-- Every output of `EagerBuild atomsOnly` is a structural eager normal form. -/
theorem EagerBuild.isEagerNormal_atomsOnly {n : Nat} {t u : LambdaKappa n}
    (h : EagerBuild atomsOnly t u) : IsEagerNormal atomsOnly u := by
  induction h with
  | var | bot | top => trivial
  | kon _ ih => exact isEagerNormal_eagerKon ih
  | lam _ ih => exact isEagerNormal_eagerLam_atomsOnly ih
  | join _ _ iha ihb => exact isEagerNormal_joinConstants iha ihb
  | appKeep _ _ hr ihf iha => exact ⟨ihf, iha, hr⟩
  | appStep _ _ _ _ _ _ ih => exact ih

/-- Under `atomsOnly`, fixed points of `EagerBuild` coincide with structural
eager normal forms. -/
theorem eagerBuild_atomsOnly_iff_isEagerNormal {n : Nat} {t : LambdaKappa n} :
    EagerBuild atomsOnly t t ↔ IsEagerNormal atomsOnly t :=
  ⟨EagerBuild.isEagerNormal_atomsOnly, IsEagerNormal.eagerBuild⟩

/-- A `LambdaKappa` term contains no binary joins. -/
def JoinFree {n : Nat} : LambdaKappa n → Prop
  | .join .. => False
  | .lam b => JoinFree b
  | .kon b => JoinFree b
  | .app f a => JoinFree f ∧ JoinFree a
  | .var _ | .bot | .top => True

/-- A `LambdaKappa` term has no binary joins inside any lambda body.
Binary joins at the top level, under `kon`, or in applications outside lambdas
are permitted. -/
def NoJoinUnderLam {n : Nat} : LambdaKappa n → Prop
  | .lam b => JoinFree b
  | .kon b => NoJoinUnderLam b
  | .app f a => NoJoinUnderLam f ∧ NoJoinUnderLam a
  | .join a b => NoJoinUnderLam a ∧ NoJoinUnderLam b
  | .var _ | .bot | .top => True

theorem joinFree_toPidgin {n : Nat} {t : LambdaKappa n} (hj : JoinFree t) :
    (toPidgin t).joinFree := by
  induction t with
  | var _ | bot | top => trivial
  | kon b ih => exact ⟨trivial, ih hj⟩
  | lam b ih => exact ih hj
  | app f a ihf iha => exact ⟨ihf hj.1, iha hj.2⟩
  | join _ _ => exact hj.elim

theorem joinFree_compOpt {n : Nat} {c f : Pidgin n} (hc : c.joinFree) (hf : f.joinFree) :
    (compOpt c f).joinFree := by
  cases f <;> first | exact hc | exact ⟨hc, hf⟩

theorem joinFree_tryAbstract {n : Nat} :
    ∀ {p : Pidgin (n + 1)} {q : Pidgin n}, p.absFree → p.joinFree →
      tryAbstract p = some q → q.joinFree
  | .var v, q, _, _, h => by
    revert h
    refine Fin.cases ?_ (fun _ h => ?_) v
    · intro h; simp only [tryAbstract, ↓reduceIte, Option.some.injEq] at h; subst h; trivial
    · simp [tryAbstract, Fin.succ_ne_zero] at h
  | .top, _, _, _, h | .bot, _, _, _, h | .I, _, _, _, h | .K, _, _, _, h
  | .B, _, _, _, h | .C, _, _, _, h | .W, _, _, _, h | .S, _, _, _, h
  | .J, _, _, _, h => by simp [tryAbstract] at h
  | .abs _, _, ha, _, _ => ha.elim
  | .join _ _, _, _, hj, _ => hj.elim
  | .app l r, q, ha, hj, h => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l <;> cases hr : tryAbstract r
    · simp [hl, hr] at h
    · rename_i ra
      have ihr := joinFree_tryAbstract ha.2 hj.2 hr
      cases ra with
      | I => simp only [hl, hr, Option.some.injEq] at h; subst h; exact Pidgin.joinFree_dropZero ha.1 hj.1
      | _ => simp only [hl, hr, Option.some.injEq] at h; subst h; exact ⟨Pidgin.joinFree_dropZero ha.1 hj.1, ihr⟩
    · rename_i la
      have ihl := joinFree_tryAbstract ha.1 hj.1 hl
      simp only [hl, hr, Option.some.injEq] at h; subst h
      exact ⟨ihl, Pidgin.joinFree_dropZero ha.2 hj.2⟩
    · rename_i la ra
      have ihl := joinFree_tryAbstract ha.1 hj.1 hl
      have ihr := joinFree_tryAbstract ha.2 hj.2 hr
      cases ra with
      | I => simp only [hl, hr, Option.some.injEq] at h; subst h; exact ⟨trivial, ihl⟩
      | _ => simp only [hl, hr, Option.some.injEq] at h; subst h; exact ⟨ihl, ihr⟩
  | .comp l r, q, ha, hj, h | .tran l r, q, ha, hj, h | .subs l r, q, ha, hj, h => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l <;> cases hr : tryAbstract r
    · simp [hl, hr] at h
    · rename_i ra
      have ihr := joinFree_tryAbstract ha.2 hj.2 hr
      cases ra with
      | I => simp only [hl, hr, Option.some.injEq] at h; subst h; exact ⟨trivial, Pidgin.joinFree_dropZero ha.1 hj.1⟩
      | _ => simp only [hl, hr, Option.some.injEq] at h; subst h; exact ⟨⟨trivial, Pidgin.joinFree_dropZero ha.1 hj.1⟩, ihr⟩
    · rename_i la
      have ihl := joinFree_tryAbstract ha.1 hj.1 hl
      have hlca := joinFree_compOpt (c := (Pidgin.B : Pidgin n)) trivial ihl
      have hlta := joinFree_compOpt (c := (Pidgin.C : Pidgin n)) trivial ihl
      have hlsa := joinFree_compOpt (c := (Pidgin.S : Pidgin n)) trivial ihl
      simp only [hl, hr, Option.some.injEq] at h; subst h
      first
      | exact ⟨hlca, Pidgin.joinFree_dropZero ha.2 hj.2⟩
      | exact ⟨hlta, Pidgin.joinFree_dropZero ha.2 hj.2⟩
      | exact ⟨hlsa, Pidgin.joinFree_dropZero ha.2 hj.2⟩
    · rename_i la ra
      have ihl := joinFree_tryAbstract ha.1 hj.1 hl
      have ihr := joinFree_tryAbstract ha.2 hj.2 hr
      have hlca := joinFree_compOpt (c := (Pidgin.B : Pidgin n)) trivial ihl
      have hlta := joinFree_compOpt (c := (Pidgin.C : Pidgin n)) trivial ihl
      have hlsa := joinFree_compOpt (c := (Pidgin.S : Pidgin n)) trivial ihl
      cases ra with
      | I =>
        simp only [hl, hr, Option.some.injEq] at h; subst h
        first | exact ⟨trivial, hlca⟩ | exact ⟨trivial, hlta⟩ | exact ⟨trivial, hlsa⟩
      | _ =>
        simp only [hl, hr, Option.some.injEq] at h; subst h
        first | exact ⟨hlca, ihr⟩ | exact ⟨hlta, ihr⟩ | exact ⟨hlsa, ihr⟩

theorem joinFree_abstract {n : Nat} {p : Pidgin (n + 1)} (ha : p.absFree) (hj : p.joinFree) :
    (abstract p).joinFree := by
  unfold abstract
  cases h : tryAbstract p with
  | some q => exact joinFree_tryAbstract ha hj h
  | none =>
    cases p <;> first | exact trivial | exact ⟨trivial, Pidgin.joinFree_dropZero ha hj⟩

theorem joinFree_convert {n : Nat} {p : Pidgin n} (hj : p.joinFree) :
    (convert p).joinFree := by
  induction p with
  | abs body ih => exact joinFree_abstract (absFree_convert body) (ih hj)
  | app _ _ ihl ihr | comp _ _ ihl ihr | tran _ _ ihl ihr | subs _ _ ihl ihr =>
    exact ⟨ihl hj.1, ihr hj.2⟩
  | join _ _ => exact hj.elim
  | top | bot | I | K | B | C | W | S | J | var _ => trivial

private theorem varCount_compOpt {n : Nat} (c f : Pidgin n) (v : Fin n)
    (hc : Pidgin.varCount v c = 0) :
    Pidgin.varCount v (compOpt c f) = Pidgin.varCount v f := by
  cases f <;> simp [compOpt, Pidgin.varCount, hc]

theorem varCount_tryAbstract_some {n : Nat} :
    ∀ {p : Pidgin (n + 1)} {q : Pidgin n}, p.absFree → p.joinFree →
      tryAbstract p = some q → (v : Fin n) → Pidgin.varCount v q = Pidgin.varCount v.succ p
  | .var w, q, _, _, h, v => by
    revert h
    refine Fin.cases ?_ (fun _ h => ?_) w
    · intro h; simp only [tryAbstract, ↓reduceIte, Option.some.injEq] at h; subst h
      simp [Pidgin.varCount, Fin.succ_ne_zero]
    · simp [tryAbstract, Fin.succ_ne_zero] at h
  | .top, _, _, _, h, _ | .bot, _, _, _, h, _ | .I, _, _, _, h, _ | .K, _, _, _, h, _
  | .B, _, _, _, h, _ | .C, _, _, _, h, _ | .W, _, _, _, h, _ | .S, _, _, _, h, _
  | .J, _, _, _, h, _ => by simp [tryAbstract] at h
  | .abs _, _, ha, _, _, _ => ha.elim
  | .join _ _, _, _, hj, _, _ => hj.elim
  | .app l r, q, ha, hj, h, v => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l <;> cases hr : tryAbstract r
    · simp [hl, hr] at h
    · rename_i ra
      have ihr := varCount_tryAbstract_some ha.2 hj.2 hr v
      have hdl := Pidgin.varCount_dropZero ha.1 v
      cases ra with
      | I =>
        simp only [hl, hr, Option.some.injEq] at h; subst h
        simp only [Pidgin.varCount] at ihr ⊢; omega
      | _ =>
        simp only [hl, hr, Option.some.injEq] at h; subst h
        change Pidgin.varCount v l.dropZero + Pidgin.varCount v _ =
          Pidgin.varCount v.succ l + Pidgin.varCount v.succ r
        omega
    · rename_i la
      have ihl := varCount_tryAbstract_some ha.1 hj.1 hl v
      have hdr := Pidgin.varCount_dropZero ha.2 v
      simp only [hl, hr, Option.some.injEq] at h; subst h
      change Pidgin.varCount v la + Pidgin.varCount v r.dropZero =
        Pidgin.varCount v.succ l + Pidgin.varCount v.succ r
      omega
    · rename_i la ra
      have ihl := varCount_tryAbstract_some ha.1 hj.1 hl v
      have ihr := varCount_tryAbstract_some ha.2 hj.2 hr v
      cases ra with
      | I =>
        simp only [hl, hr, Option.some.injEq] at h; subst h
        simp only [Pidgin.varCount] at ihr ⊢; omega
      | _ =>
        simp only [hl, hr, Option.some.injEq] at h; subst h
        change Pidgin.varCount v la + Pidgin.varCount v _ =
          Pidgin.varCount v.succ l + Pidgin.varCount v.succ r
        omega
  | .comp l r, q, ha, hj, h, v | .tran l r, q, ha, hj, h, v | .subs l r, q, ha, hj, h, v => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l <;> cases hr : tryAbstract r
    · simp [hl, hr] at h
    · rename_i ra
      have ihr := varCount_tryAbstract_some ha.2 hj.2 hr v
      have hdl := Pidgin.varCount_dropZero ha.1 v
      cases ra with
      | I =>
        simp only [hl, hr, Option.some.injEq] at h; subst h
        simp only [Pidgin.varCount] at ihr ⊢; omega
      | _ =>
        simp only [hl, hr, Option.some.injEq] at h; subst h
        change (0 + Pidgin.varCount v l.dropZero) + Pidgin.varCount v _ =
          Pidgin.varCount v.succ l + Pidgin.varCount v.succ r
        omega
    · rename_i la
      have ihl := varCount_tryAbstract_some ha.1 hj.1 hl v
      have hdr := Pidgin.varCount_dropZero ha.2 v
      have hcB := varCount_compOpt .B la v rfl
      have hcC := varCount_compOpt .C la v rfl
      have hcS := varCount_compOpt .S la v rfl
      simp only [hl, hr, Option.some.injEq] at h; subst h
      change Pidgin.varCount v _ + Pidgin.varCount v r.dropZero =
        Pidgin.varCount v.succ l + Pidgin.varCount v.succ r
      omega
    · rename_i la ra
      have ihl := varCount_tryAbstract_some ha.1 hj.1 hl v
      have ihr := varCount_tryAbstract_some ha.2 hj.2 hr v
      have hcB := varCount_compOpt .B la v rfl
      have hcC := varCount_compOpt .C la v rfl
      have hcS := varCount_compOpt .S la v rfl
      cases ra with
      | I =>
        simp only [hl, hr, Option.some.injEq] at h; subst h
        change 0 + Pidgin.varCount v _ = Pidgin.varCount v.succ l + Pidgin.varCount v.succ r
        simp only [Pidgin.varCount] at ihr; omega
      | _ =>
        simp only [hl, hr, Option.some.injEq] at h; subst h
        change Pidgin.varCount v _ + Pidgin.varCount v _ =
          Pidgin.varCount v.succ l + Pidgin.varCount v.succ r
        omega

theorem varCount_abstract {n : Nat} {p : Pidgin (n + 1)} (ha : p.absFree) (hj : p.joinFree)
    (v : Fin n) :
    Pidgin.varCount v (abstract p) = Pidgin.varCount v.succ p := by
  unfold abstract
  cases h : tryAbstract p with
  | some q => exact varCount_tryAbstract_some ha hj h v
  | none =>
    have hd := Pidgin.varCount_dropZero ha v
    cases p <;> simp [Pidgin.varCount] at hd ⊢ <;> omega

theorem varCount_convert_toPidgin {n : Nat} {t : LambdaKappa n} (hj : JoinFree t) (v : Fin n) :
    Pidgin.varCount v (convert (toPidgin t)) = LambdaKappa.varCount v t := by
  induction t with
  | var _ | bot | top => rfl
  | kon b ih => exact Nat.zero_add _ |>.trans (ih hj v)
  | lam b ih =>
    rw [toPidgin, convert, varCount_abstract (absFree_convert _) (joinFree_convert (joinFree_toPidgin hj))]
    exact ih hj v.succ
  | app f a ihf iha =>
    change Pidgin.varCount v (convert (toPidgin f)) + Pidgin.varCount v (convert (toPidgin a)) =
      LambdaKappa.varCount v f + LambdaKappa.varCount v a
    rw [ihf hj.1 v, iha hj.2 v]
  | join _ _ => exact hj.elim

theorem varCount_zero_of_tryAbstract_eq_I {n : Nat} :
    ∀ {p : Pidgin (n + 1)}, p.absFree → p.joinFree →
      tryAbstract p = some .I → Pidgin.varCount 0 p = 1
  | .var w, _, _, h => by
    revert h
    refine Fin.cases ?_ (fun _ h => ?_) w
    · intro _; rfl
    · simp [tryAbstract, Fin.succ_ne_zero] at h
  | .top, _, _, h | .bot, _, _, h | .I, _, _, h | .K, _, _, h | .B, _, _, h
  | .C, _, _, h | .W, _, _, h | .S, _, _, h | .J, _, _, h => by simp [tryAbstract] at h
  | .abs _, ha, _, _ => ha.elim
  | .join _ _, _, hj, _ => hj.elim
  | .app l r, ha, hj, h => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l <;> cases hr : tryAbstract r
    · simp [hl, hr] at h
    · rename_i ra
      cases ra with
      | I =>
        have hvl := varCount_zero_of_tryAbstract_none ha.1 hl
        have hvr := varCount_zero_of_tryAbstract_eq_I ha.2 hj.2 hr
        change Pidgin.varCount 0 l + Pidgin.varCount 0 r = 1
        omega
      | _ => simp [hl, hr] at h
    · simp [hl, hr] at h
    · rename_i la ra; cases ra <;> simp [hl, hr] at h
  | .comp l r, _, _, h | .tran l r, _, _, h | .subs l r, _, _, h => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l <;> cases hr : tryAbstract r
    · simp [hl, hr] at h
    · rename_i ra; cases ra <;> simp [hl, hr] at h
    · simp [hl, hr] at h
    · rename_i la ra; cases ra <;> simp [hl, hr] at h

private theorem apply_eval_compOpt {n : Nat} (c f : Pidgin n) :
    apply ((eval (compOpt c f)).rename Fin.succ) (.term (.var 0)) =
      apply ((eval c).rename Fin.succ) (apply ((eval f).rename Fin.succ) (.term (.var 0))) := by
  by_cases hI : f = .I
  · subst hI; simp only [compOpt, eval, Value.rename, apply_combI_var]
  · have hc : compOpt c f = .comp c f := by
      cases f <;> first | exact (hI rfl).elim | rfl
    rw [hc, eval, Value.rename, apply_combB2_var]

/-- When `p` is `abs`-free and `join`-free, applying the shifted `Value` of
`tryAbstract p` to `.var 0` recovers `eval p` identically. -/
theorem apply_eval_tryAbstract {n : Nat} :
    ∀ {p : Pidgin (n + 1)} {q : Pidgin n}, p.absFree → p.joinFree →
      tryAbstract p = some q →
      apply ((eval q).rename Fin.succ) (.term (.var 0)) = eval p
  | .var v, q, _, _, h => by
    revert h
    refine Fin.cases ?_ (fun _ h => ?_) v
    · intro h; simp only [tryAbstract, ↓reduceIte, Option.some.injEq] at h; subst h
      simp [eval, Value.rename]
    · simp [tryAbstract, Fin.succ_ne_zero] at h
  | .top, _, _, _, h | .bot, _, _, _, h | .I, _, _, _, h | .K, _, _, _, h
  | .B, _, _, _, h | .C, _, _, _, h | .W, _, _, _, h | .S, _, _, _, h
  | .J, _, _, _, h => by simp [tryAbstract] at h
  | .abs _, _, ha, _, _ => ha.elim
  | .join _ _, _, _, hj, _ => hj.elim
  | .app l r, q, ha, hj, h => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l with
    | none =>
      have hvl := varCount_zero_of_tryAbstract_none ha.1 hl
      have hel : (eval l.dropZero).rename Fin.succ = eval l := by
        rw [← eval_rename, Pidgin.rename_dropZero_of_varCount_zero ha.1 hvl]
      cases hr : tryAbstract r with
      | none => simp [hl, hr] at h
      | some ra =>
        have ihr := apply_eval_tryAbstract ha.2 hj.2 hr
        cases ra with
        | I =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          simp only [eval, Value.rename, apply_combI_var] at ihr
          rw [eval, hel, ← ihr]
        | _ =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          change apply (Value.rename Fin.succ (.combB2 (eval l.dropZero) (eval _))) _ = _
          rw [Value.rename, apply_combB2_var, hel, ihr]; rfl
    | some la =>
      have ihl := apply_eval_tryAbstract ha.1 hj.1 hl
      cases hr : tryAbstract r with
      | none =>
        have hvr := varCount_zero_of_tryAbstract_none ha.2 hr
        have her : (eval r.dropZero).rename Fin.succ = eval r := by
          rw [← eval_rename, Pidgin.rename_dropZero_of_varCount_zero ha.2 hvr]
        simp only [hl, hr, Option.some.injEq] at h; subst h
        change apply (Value.rename Fin.succ (.combC2 (eval la) (eval r.dropZero))) _ = _
        rw [Value.rename, apply_combC2_var, ihl, her]; rfl
      | some ra =>
        have ihr := apply_eval_tryAbstract ha.2 hj.2 hr
        cases ra with
        | I =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          simp only [eval, Value.rename, apply_combI_var] at ihr
          have hw : eval (.app .W la) = .combW1 (eval la) := by rw [eval, eval, apply_combW0]
          rw [hw, Value.rename, apply_combW1_var, ihl, ihr]; rfl
        | _ =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          change apply (Value.rename Fin.succ (.combS2 (eval la) (eval _))) _ = _
          rw [Value.rename, apply_combS2_var, ihl, ihr]; rfl
  | .comp l r, q, ha, hj, h => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l with
    | none =>
      have hvl := varCount_zero_of_tryAbstract_none ha.1 hl
      have hel : (eval l.dropZero).rename Fin.succ = eval l := by
        rw [← eval_rename, Pidgin.rename_dropZero_of_varCount_zero ha.1 hvl]
      cases hr : tryAbstract r with
      | none => simp [hl, hr] at h
      | some ra =>
        have ihr := apply_eval_tryAbstract ha.2 hj.2 hr
        cases ra with
        | I =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          simp only [eval, Value.rename, apply_combI_var] at ihr
          have hb : eval (.app .B l.dropZero) = .combB1 (eval l.dropZero) := by
            rw [eval, eval, apply_combB0]
          rw [hb, Value.rename, apply_combB1, hel, ihr]; rfl
        | _ =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          have heq : ∀ x : Pidgin n, eval (.comp (.app .B l.dropZero) x) =
              .combB2 (.combB1 (eval l.dropZero)) (eval x) := fun x => by
            rw [eval, eval, eval, apply_combB0]
          rw [heq, Value.rename, Value.rename, apply_combB2_var, ihr, apply_combB1, hel]; rfl
    | some la =>
      have ihl := apply_eval_tryAbstract ha.1 hj.1 hl
      have hlca : apply ((eval (compOpt .B la)).rename Fin.succ) (.term (.var 0)) =
          .combB1 (eval l) := by
        rw [apply_eval_compOpt, ihl, eval, Value.rename, apply_combB0]
      cases hr : tryAbstract r with
      | none =>
        have hvr := varCount_zero_of_tryAbstract_none ha.2 hr
        have her : (eval r.dropZero).rename Fin.succ = eval r := by
          rw [← eval_rename, Pidgin.rename_dropZero_of_varCount_zero ha.2 hvr]
        simp only [hl, hr, Option.some.injEq] at h; subst h
        change apply (Value.rename Fin.succ (.combC2 (eval (compOpt .B la)) (eval r.dropZero))) _ = _
        rw [Value.rename, apply_combC2_var, hlca, her, apply_combB1]; rfl
      | some ra =>
        have ihr := apply_eval_tryAbstract ha.2 hj.2 hr
        cases ra with
        | I =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          simp only [eval, Value.rename, apply_combI_var] at ihr
          have hw : eval (.app .W (compOpt .B la)) = .combW1 (eval (compOpt .B la)) := by
            rw [eval, eval, apply_combW0]
          rw [hw, Value.rename, apply_combW1_var, hlca, ihr, apply_combB1]; rfl
        | _ =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          change apply (Value.rename Fin.succ (.combS2 (eval (compOpt .B la)) (eval _))) _ = _
          rw [Value.rename, apply_combS2_var, hlca, ihr, apply_combB1]; rfl
  | .tran l r, q, ha, hj, h => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l with
    | none =>
      have hvl := varCount_zero_of_tryAbstract_none ha.1 hl
      have hel : (eval l.dropZero).rename Fin.succ = eval l := by
        rw [← eval_rename, Pidgin.rename_dropZero_of_varCount_zero ha.1 hvl]
      cases hr : tryAbstract r with
      | none => simp [hl, hr] at h
      | some ra =>
        have ihr := apply_eval_tryAbstract ha.2 hj.2 hr
        cases ra with
        | I =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          simp only [eval, Value.rename, apply_combI_var] at ihr
          have hc : eval (.app .C l.dropZero) = .combC1 (eval l.dropZero) := by
            rw [eval, eval, apply_combC0]
          rw [hc, Value.rename, apply_combC1, hel, ihr]; rfl
        | _ =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          have heq : ∀ x : Pidgin n, eval (.comp (.app .C l.dropZero) x) =
              .combB2 (.combC1 (eval l.dropZero)) (eval x) := fun x => by
            rw [eval, eval, eval, apply_combC0]
          rw [heq, Value.rename, Value.rename, apply_combB2_var, ihr, apply_combC1, hel]; rfl
    | some la =>
      have ihl := apply_eval_tryAbstract ha.1 hj.1 hl
      have hlta : apply ((eval (compOpt .C la)).rename Fin.succ) (.term (.var 0)) =
          .combC1 (eval l) := by
        rw [apply_eval_compOpt, ihl, eval, Value.rename, apply_combC0]
      cases hr : tryAbstract r with
      | none =>
        have hvr := varCount_zero_of_tryAbstract_none ha.2 hr
        have her : (eval r.dropZero).rename Fin.succ = eval r := by
          rw [← eval_rename, Pidgin.rename_dropZero_of_varCount_zero ha.2 hvr]
        simp only [hl, hr, Option.some.injEq] at h; subst h
        change apply (Value.rename Fin.succ (.combC2 (eval (compOpt .C la)) (eval r.dropZero))) _ = _
        rw [Value.rename, apply_combC2_var, hlta, her, apply_combC1]; rfl
      | some ra =>
        have ihr := apply_eval_tryAbstract ha.2 hj.2 hr
        cases ra with
        | I =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          simp only [eval, Value.rename, apply_combI_var] at ihr
          have hw : eval (.app .W (compOpt .C la)) = .combW1 (eval (compOpt .C la)) := by
            rw [eval, eval, apply_combW0]
          rw [hw, Value.rename, apply_combW1_var, hlta, ihr, apply_combC1]; rfl
        | _ =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          change apply (Value.rename Fin.succ (.combS2 (eval (compOpt .C la)) (eval _))) _ = _
          rw [Value.rename, apply_combS2_var, hlta, ihr, apply_combC1]; rfl
  | .subs l r, q, ha, hj, h => by
    simp only [tryAbstract] at h
    cases hl : tryAbstract l with
    | none =>
      have hvl := varCount_zero_of_tryAbstract_none ha.1 hl
      have hel : (eval l.dropZero).rename Fin.succ = eval l := by
        rw [← eval_rename, Pidgin.rename_dropZero_of_varCount_zero ha.1 hvl]
      cases hr : tryAbstract r with
      | none => simp [hl, hr] at h
      | some ra =>
        have ihr := apply_eval_tryAbstract ha.2 hj.2 hr
        cases ra with
        | I =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          simp only [eval, Value.rename, apply_combI_var] at ihr
          have hs : eval (.app .S l.dropZero) = .combS1 (eval l.dropZero) := by
            rw [eval, eval, apply_combS0]
          rw [hs, Value.rename, apply_combS1, hel, ihr]; rfl
        | _ =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          have heq : ∀ x : Pidgin n, eval (.comp (.app .S l.dropZero) x) =
              .combB2 (.combS1 (eval l.dropZero)) (eval x) := fun x => by
            rw [eval, eval, eval, apply_combS0]
          rw [heq, Value.rename, Value.rename, apply_combB2_var, ihr, apply_combS1, hel]; rfl
    | some la =>
      have ihl := apply_eval_tryAbstract ha.1 hj.1 hl
      have hlsa : apply ((eval (compOpt .S la)).rename Fin.succ) (.term (.var 0)) =
          .combS1 (eval l) := by
        rw [apply_eval_compOpt, ihl, eval, Value.rename, apply_combS0]
      cases hr : tryAbstract r with
      | none =>
        have hvr := varCount_zero_of_tryAbstract_none ha.2 hr
        have her : (eval r.dropZero).rename Fin.succ = eval r := by
          rw [← eval_rename, Pidgin.rename_dropZero_of_varCount_zero ha.2 hvr]
        simp only [hl, hr, Option.some.injEq] at h; subst h
        change apply (Value.rename Fin.succ (.combC2 (eval (compOpt .S la)) (eval r.dropZero))) _ = _
        rw [Value.rename, apply_combC2_var, hlsa, her, apply_combS1]; rfl
      | some ra =>
        have ihr := apply_eval_tryAbstract ha.2 hj.2 hr
        cases ra with
        | I =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          simp only [eval, Value.rename, apply_combI_var] at ihr
          have hw : eval (.app .W (compOpt .S la)) = .combW1 (eval (compOpt .S la)) := by
            rw [eval, eval, apply_combW0]
          rw [hw, Value.rename, apply_combW1_var, hlsa, ihr, apply_combS1]; rfl
        | _ =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          change apply (Value.rename Fin.succ (.combS2 (eval (compOpt .S la)) (eval _))) _ = _
          rw [Value.rename, apply_combS2_var, hlsa, ihr, apply_combS1]; rfl

/-- Reading back `abstract p` on an `abs`-free, `join`-free Pidgin term equals
`eagerLam (reify (eval p))`. -/
theorem reify_eval_abstract {n : Nat} {p : Pidgin (n + 1)} (ha : p.absFree) (hj : p.joinFree) :
    reify (eval (abstract p)) = eagerLam (reify (eval p)) := by
  unfold abstract
  cases h : tryAbstract p with
  | some q =>
    rw [reify_eq_eagerLam_apply_var0 (eval q), apply_eval_tryAbstract ha hj h]
  | none =>
    have hv := varCount_zero_of_tryAbstract_none ha h
    have hep : (eval p.dropZero).rename Fin.succ = eval p := by
      rw [← eval_rename, Pidgin.rename_dropZero_of_varCount_zero ha hv]
    cases p with
    | top =>
      simp only [eval, reify_term]
      rw [eagerLam.eq_def]; rfl
    | bot =>
      simp only [eval, reify_term]
      rw [eagerLam.eq_def]; rfl
    | _ =>
      simp only [eval, apply_combK0, reify_combK1, hep]

/-- Whenever variable `0` occurs at least twice in an `abs`-free, `join`-free
Pidgin term `p`, `eval (abstract p)` has at most one missing argument. -/
theorem missing_eval_abstract_le_one {n : Nat} {p : Pidgin (n + 1)}
    (ha : p.absFree) (hj : p.joinFree) (hge : 2 ≤ Pidgin.varCount 0 p) :
    (eval (abstract p)).missing ≤ 1 := by
  unfold abstract
  cases h : tryAbstract p with
  | none =>
    have hv := varCount_zero_of_tryAbstract_none ha h
    omega
  | some q =>
    cases p with
    | var _ =>
      simp [Pidgin.varCount] at hge
      split at hge <;> omega
    | top | bot | I | K | B | C | W | S | J =>
      simp [Pidgin.varCount] at hge
    | abs _ => exact ha.elim
    | join _ _ => exact hj.elim
    | app l r =>
      simp only [tryAbstract] at h
      cases hl : tryAbstract l <;> cases hr : tryAbstract r
      · simp [hl, hr] at h
      · rename_i ra
        cases ra with
        | I =>
          have hvl := varCount_zero_of_tryAbstract_none ha.1 hl
          have hvr := varCount_zero_of_tryAbstract_eq_I ha.2 hj.2 hr
          change 2 ≤ Pidgin.varCount 0 l + Pidgin.varCount 0 r at hge
          omega
        | _ =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          simp [eval, Value.missing]
      · simp only [hl, hr, Option.some.injEq] at h; subst h
        simp [eval, Value.missing]
      · rename_i la ra
        cases ra <;>
          (simp only [hl, hr, Option.some.injEq] at h; subst h; simp [eval, apply_combW0, Value.missing])
    | comp l r | tran l r | subs l r =>
      simp only [tryAbstract] at h
      cases hl : tryAbstract l <;> cases hr : tryAbstract r
      · simp [hl, hr] at h
      · rename_i ra
        cases ra with
        | I =>
          have hvl := varCount_zero_of_tryAbstract_none ha.1 hl
          have hvr := varCount_zero_of_tryAbstract_eq_I ha.2 hj.2 hr
          change 2 ≤ Pidgin.varCount 0 l + Pidgin.varCount 0 r at hge
          omega
        | _ =>
          simp only [hl, hr, Option.some.injEq] at h; subst h
          simp [eval, Value.missing]
      · simp only [hl, hr, Option.some.injEq] at h; subst h
        simp [eval, Value.missing]
      · rename_i la ra
        cases ra <;>
          (simp only [hl, hr, Option.some.injEq] at h; subst h; simp [eval, apply_combW0, Value.missing])

private theorem eval_convert_toPidgin_of_isEagerNormal
    {copy : {n : Nat} → LambdaKappa n → Bool}
    (hvar : ∀ {m : Nat} (v : Fin m), copy (.var v) = true)
    {n : Nat} (t : LambdaKappa n)
    (hn : IsEagerNormal copy t) (hj : NoJoinUnderLam t) :
    reify (eval (convert (toPidgin t))) = t ∧
      (∀ f a, t = .app f a → eval (convert (toPidgin t)) = .term t) := by
  induction t with
  | var v => exact ⟨by simp [toPidgin, convert, eval], fun _ _ h => by cases h⟩
  | bot => exact ⟨by simp [toPidgin, convert, eval], fun _ _ h => by cases h⟩
  | top => exact ⟨by simp [toPidgin, convert, eval], fun _ _ h => by cases h⟩
  | kon b ih =>
    obtain ⟨ihr, _⟩ := ih hn.1 hj
    refine ⟨?_, fun _ _ h => by cases h⟩
    simp only [toPidgin, convert, eval, apply_combK0, reify_combK1, reify_rename, ihr]
    rw [eagerLam.eq_def, ite_eq_left (varCount_zero_rename_succ b), dropZero_rename_succ]
    cases b with
    | bot | top | join _ _ => exact hn.2.elim
    | var _ | app _ _ | lam _ | kon _ => rfl
  | lam b ih =>
    have hjb : NoJoinUnderLam b := by
      have : ∀ {m : Nat} {u : LambdaKappa m}, JoinFree u → NoJoinUnderLam u := by
        intro m u hu
        induction u with
        | var _ | bot | top => trivial
        | kon _ ihu => exact ihu hu
        | lam _ _ => exact hu
        | app _ _ ih1 ih2 => exact ⟨ih1 hu.1, ih2 hu.2⟩
        | join _ _ => exact hu.elim
      exact this hj
    obtain ⟨ihr, _⟩ := ih hn.1 hjb
    refine ⟨?_, fun _ _ h => by cases h⟩
    rw [toPidgin, convert,
      reify_eval_abstract (absFree_convert _) (joinFree_convert (joinFree_toPidgin hj)), ihr]
    rw [eagerLam.eq_def, ite_eq_right hn.2.1]
    cases b with
    | join _ _ => exact hn.2.2.elim
    | app f a =>
      cases a with
      | var v => exact ite_eq_right hn.2.2
      | bot | top | app _ _ | join _ _ | lam _ | kon _ => rfl
    | var _ | bot | top | lam _ | kon _ => rfl
  | join a b iha ihb =>
    obtain ⟨ihra, _⟩ := iha hn.1 hj.1
    obtain ⟨ihrb, _⟩ := ihb hn.2.1 hj.2
    refine ⟨?_, fun _ _ h => by cases h⟩
    simp only [toPidgin, convert, eval, reify_term, ihra, ihrb]
    cases a <;> cases b <;> first
      | rfl | exact (hn.2.2.1 rfl).elim | exact (hn.2.2.2.1 rfl).elim
      | exact (hn.2.2.2.2.1 rfl).elim | exact (hn.2.2.2.2.2 rfl).elim
  | app f a ihf iha =>
    obtain ⟨ihrf, ihaf⟩ := ihf hn.1 hj.1
    obtain ⟨ihra, _⟩ := iha hn.2.1 hj.2
    have hterm : eval (convert (toPidgin (.app f a))) = .term (.app f a) := by
      simp only [toPidgin, convert, eval]
      have hroot := hn.2.2
      cases f with
      | bot | top | kon _ => simp [eagerAppRoot] at hroot
      | var v =>
        simp only [toPidgin, convert, eval, apply_term, ihra]
      | app f1 f2 =>
        rw [ihaf f1 f2 rfl, apply_term, ihra]
      | join l r =>
        simp only [toPidgin, convert, eval, apply_term, ihra]
        have heq : joinConstants (reify (eval (convert (toPidgin l))))
            (reify (eval (convert (toPidgin r)))) = .join l r := by
          simpa [toPidgin, convert, eval] using ihrf
        rw [heq]
      | lam b =>
        simp only [eagerAppRoot] at hroot
        by_cases hc : varCount 0 b ≤ 1 ∨ copy a = true
        · rw [dite_eq_left hc] at hroot; cases hroot
        · push Not at hc
          have hge : 2 ≤ LambdaKappa.varCount 0 b := by omega
          have hcopy : copy a = false := by
            cases hca : copy a
            · rfl
            · exact (hc.2 hca).elim
          have ha_nonvar : (eval (convert (toPidgin a))).asVar? = none := by
            cases hq : (eval (convert (toPidgin a))).asVar? with
            | none => rfl
            | some v =>
              have hva := Value.eq_term_var_of_asVar?_eq_some hq
              have ha_eq : a = .var v := by rw [← ihra, hva, reify_term]
              rw [ha_eq, hvar v] at hcopy
              cases hcopy
          have hm : (eval (convert (toPidgin (.lam b)))).missing ≤ 1 := by
            rw [toPidgin, convert]
            apply missing_eval_abstract_le_one (absFree_convert _)
              (joinFree_convert (joinFree_toPidgin hj.1))
            rw [varCount_convert_toPidgin hj.1 0]
            exact hge
          cases hmv : (eval (convert (toPidgin (.lam b)))).missing with
          | zero =>
            cases hv : eval (convert (toPidgin (.lam b))) with
            | term t' =>
              have ht' : t' = .lam b := by rw [← ihrf, hv, reify_term]
              rw [ht', apply_term, ihra]
            | _ => simp [hv, Value.missing] at hmv
          | succ m =>
            have hm1 : (eval (convert (toPidgin (.lam b)))).missing = 1 := by omega
            rw [apply_of_missing_one_nonvar hm1 ha_nonvar, ihrf, ihra]
    exact ⟨by rw [hterm, reify_term], fun _ _ _ => hterm⟩

/-- Exact 1:1 syntactic round-trip theorem: for any copy policy that copies all
variables, every structural eager normal form with no binary joins under lambdas
round-trips identically through `toPidgin`, `convert`, and `toTerm`. -/
theorem toTerm_convert_toPidgin_of_isEagerNormal
    {copy : {n : Nat} → LambdaKappa n → Bool}
    (hvar : ∀ {m : Nat} (v : Fin m), copy (.var v) = true)
    {n : Nat} {t : LambdaKappa n}
    (hn : IsEagerNormal copy t) (hj : NoJoinUnderLam t) :
    toTerm (convert (toPidgin t)) = t :=
  (eval_convert_toPidgin_of_isEagerNormal hvar t hn hj).1

/-- Exact 1:1 round-trip theorem for `atomsOnly`, stated directly on fixed
points of `EagerBuild atomsOnly`. -/
theorem toTerm_convert_toPidgin_atomsOnly
    {n : Nat} {t : LambdaKappa n}
    (hb : EagerBuild atomsOnly t t) (hj : NoJoinUnderLam t) :
    toTerm (convert (toPidgin t)) = t :=
  toTerm_convert_toPidgin_of_isEagerNormal (fun _ => rfl) hb.isEagerNormal_atomsOnly hj

/-! ### Binary-join examples under lambdas -/

/-- Under ordered binary joins (without ACI quotienting), `tryAbstract` swaps
`x | y` to `y | x` when `x` is the bound variable and `y` does not use it. -/
theorem join_under_lam_swap_example :
    let t : LambdaKappa 1 := .lam (.app (.var 0) (.join (.var 0) (.var 1)))
    EagerBuild atomsOnly t t ∧
      toTerm (convert (toPidgin t)) = .lam (.app (.var 0) (.join (.var 1) (.var 0))) ∧
      toTerm (convert (toPidgin t)) ≠ t := by
  intro t
  have heq : toTerm (convert (toPidgin t)) = .lam (.app (.var 0) (.join (.var 1) (.var 0))) := by
    have hdrop : (Pidgin.var (1 : Fin 2)).dropZero = .var (0 : Fin 1) := rfl
    simp only [t, toTerm, convert, toPidgin, tryAbstract, abstract, hdrop, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide,
      eval, apply_combJ0, reify_combS2, Value.rename, apply_combI_var, apply_combJ1_var,
      reify_term, apply_term, LambdaKappa.rename, joinConstants]
    rw [eagerLam.eq_def]
    rfl
  refine ⟨?_, heq, ?_⟩
  · apply IsEagerNormal.eagerBuild
    refine ⟨⟨trivial, ⟨trivial, trivial, (by intro h; cases h), (by intro h; cases h),
      (by intro h; cases h), (by intro h; cases h)⟩, rfl⟩, by decide, trivial⟩
  · rw [heq]
    intro h
    dsimp only [t] at h
    cases h

/-- Under ordered binary joins, `tryAbstract` collapses `x | x` to `x` via
idempotence. -/
theorem join_under_lam_idem_example :
    let t : LambdaKappa 0 := .lam (.app (.var 0) (.join (.var 0) (.var 0)))
    EagerBuild atomsOnly t t ∧
      toTerm (convert (toPidgin t)) = .lam (.app (.var 0) (.var 0)) ∧
      toTerm (convert (toPidgin t)) ≠ t := by
  intro t
  have heq : toTerm (convert (toPidgin t)) = .lam (.app (.var 0) (.var 0)) := by
    simp only [t, toTerm, convert, toPidgin, tryAbstract, abstract, ↓reduceIte,
      eval, apply_combW0, reify_combW1, Value.rename, apply_combI_var, apply_term, reify_term]
    rw [eagerLam.eq_def]
    rfl
  refine ⟨?_, heq, ?_⟩
  · apply IsEagerNormal.eagerBuild
    refine ⟨⟨trivial, ⟨trivial, trivial, (by intro h; cases h), (by intro h; cases h),
      (by intro h; cases h), (by intro h; cases h)⟩, rfl⟩, by decide, trivial⟩
  · rw [heq]
    intro h
    dsimp only [t] at h
    cases h

/-! ### Checked counterexample under `cappedAffineCopy` -/

/-- When `w.varSucc > 0`, `cappedAffineCopy w cap` rejects copying a variable
of sufficiently large index `k`, so `APP(DELTA, VAR k)` is a fixed point of
`EagerBuild (cappedAffineCopy w cap)`. Because `apply` unfolds saturated
combinators on any bare variable without checking `copy`, Pidgin round-trip
unfolds it to `APP(VAR k, VAR k) ≠ APP(DELTA, VAR k)`. -/
theorem cappedAffineCopy_roundtrip_counterexample (w : Weights) (hw : 0 < w.varSucc) (cap : Nat) :
    let k := cap + 1
    let v : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    let t : LambdaKappa (k + 1) := .app delta (.var v)
    EagerBuild (cappedAffineCopy w cap) t t ∧
      NoJoinUnderLam t ∧
      toTerm (convert (toPidgin t)) = .app (.var v) (.var v) ∧
      toTerm (convert (toPidgin t)) ≠ t := by
  intro k v t
  have hcopy : cappedAffineCopy w cap (.var v) = false := by
    have hgt : cap < complexity w (.var v) := by
      simp only [complexity, v, k]
      have : cap + 1 ≤ (cap + 1) * w.varSucc := Nat.le_mul_of_pos_right (cap + 1) hw
      omega
    simp [cappedAffineCopy, isAffine, Nat.not_le.mpr hgt]
  have hroot : eagerAppRoot (cappedAffineCopy w cap) delta (.var v) = none := by
    simp [eagerAppRoot, delta, varCount, hcopy]
  have heq : toTerm (convert (toPidgin t)) = .app (.var v) (.var v) := by
    simp [t, delta, toTerm, convert, toPidgin, tryAbstract, abstract, eval]
  refine ⟨.appKeep (EagerBuild.delta _ _) (.var v) hroot, ⟨⟨trivial, trivial⟩, trivial⟩, heq, ?_⟩
  rw [heq]
  intro h
  dsimp only [t, delta] at h
  cases h

end Hstar.LambdaKappa
