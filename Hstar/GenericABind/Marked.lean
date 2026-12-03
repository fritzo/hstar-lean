module

public import Hstar.GenericABind.ScopedReadback
import Mathlib.Data.List.Forall2

/-! Marked programs for the open unit law. A source program uses the
identity at marked positions, and the target program uses the unit
function `λx. s (r x)` of one live pair at the same positions. -/

@[expose] public section

namespace Hstar.GenericABind

/-- The unit function of the pair `a` at any de Bruijn depth. -/
def unitAt (a : Nat) {n : Nat} : Expr n :=
  .lam (.app (.atom (.sec a)) (.app (.atom (.retract a)) (.var 0)))

theorem unitFunction_eq_unitAt (a : Nat) : unitFunction a = unitAt a := rfl

@[simp] theorem unitAt_rename (a : Nat) {n m : Nat} (ρ : Fin n → Fin m) :
    (unitAt a).rename ρ = unitAt a := rfl

@[simp] theorem unitAt_subst (a : Nat) {n m : Nat} (σ : Fin n → Expr m) :
    (unitAt a).subst σ = unitAt a := rfl

@[simp] theorem unitAt_round (a : Nat) {n : Nat} (ns : List Nat) :
    (unitAt a : Expr n).round ns = unitAt a := rfl

/-- The source and target agree except that some identities `λx. x` of
the source are unit functions of the pair `a` in the target. -/
inductive Marked (a : Nat) : {n : Nat} → Expr n → Expr n → Prop where
  | var {n : Nat} (i : Fin n) : Marked a (.var i) (.var i)
  | code {n : Nat} (c : Observation.Code) : Marked a (.code (n := n) c) (.code c)
  | atom {n : Nat} (x : Atom) : Marked a (.atom (n := n) x) (.atom x)
  | app {n : Nat} {f f' x x' : Expr n} : Marked a f f' → Marked a x x' →
      Marked a (.app f x) (.app f' x')
  | join {n : Nat} {f f' x x' : Expr n} : Marked a f f' → Marked a x x' →
      Marked a (.join f x) (.join f' x')
  | lam {n : Nat} {b b' : Expr (n + 1)} : Marked a b b' → Marked a (.lam b) (.lam b')
  | bind {n : Nat} {b b' : Expr (n + 2)} : Marked a b b' → Marked a (.bind b) (.bind b')
  | unit {n : Nat} : Marked a (.lam (.var 0) : Expr n) (unitAt a)

namespace Marked

theorem refl (a : Nat) {n : Nat} (t : Expr n) : Marked a t t := by
  induction t with
  | var i => exact .var i
  | code c => exact .code c
  | atom x => exact .atom x
  | app _ _ hf hx => exact .app hf hx
  | join _ _ hf hx => exact .join hf hx
  | lam _ hb => exact .lam hb
  | bind _ hb => exact .bind hb

theorem rename {a n m : Nat} {t t' : Expr n} (h : Marked a t t') (ρ : Fin n → Fin m) :
    Marked a (t.rename ρ) (t'.rename ρ) := by
  induction h generalizing m with
  | var i => exact .var _
  | code c => exact .code c
  | atom x => exact .atom x
  | app _ _ hf hx => exact .app (hf ρ) (hx ρ)
  | join _ _ hf hx => exact .join (hf ρ) (hx ρ)
  | lam _ hb => exact .lam (hb _)
  | bind _ hb => exact .bind (hb _)
  | unit => exact .unit

private theorem liftSub {a n m : Nat} {σ σ' : Fin n → Expr m}
    (h : ∀ i, Marked a (σ i) (σ' i)) (i : Fin (n + 1)) :
    Marked a (Expr.liftSub σ i) (Expr.liftSub σ' i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact .var 0
  · exact (h j).rename Fin.succ

theorem subst {a n m : Nat} {t t' : Expr n} (h : Marked a t t') {σ σ' : Fin n → Expr m}
    (hσ : ∀ i, Marked a (σ i) (σ' i)) : Marked a (t.subst σ) (t'.subst σ') := by
  induction h generalizing m with
  | var i => exact hσ i
  | code c => exact .code c
  | atom x => exact .atom x
  | app _ _ hf hx => exact .app (hf hσ) (hx hσ)
  | join _ _ hf hx => exact .join (hf hσ) (hx hσ)
  | lam _ hb => exact .lam (hb (liftSub hσ))
  | bind _ hb => exact .bind (hb (liftSub (liftSub hσ)))
  | unit => exact .unit

theorem beta {a : Nat} {b b' : Expr 1} {x x' : Expr 0} (hb : Marked a b b') (hx : Marked a x x') :
    Marked a (b.beta x) (b'.beta x') :=
  hb.subst (fun _ => hx)

theorem openPair {a : Nat} {b b' : Expr 2} (hb : Marked a b b') (name : Nat) :
    Marked a (b.openPair name) (b'.openPair name) := by
  apply hb.subst
  intro i
  refine Fin.cases ?_ (fun _ => ?_) i
  · exact .atom _
  · exact .atom _

theorem round {a n : Nat} {t t' : Expr n} (h : Marked a t t') (ns : List Nat) :
    Marked a (t.round ns) (t'.round ns) := by
  induction h with
  | var i => exact .var i
  | code c => exact .code c
  | atom x =>
    cases x with
    | rigid b =>
      by_cases hb : b ∈ ns
      · simp only [Expr.round, hb, ite_true]
        exact .code _
      · simp only [Expr.round, hb, ite_false]
        exact .atom _
    | retract | sec => exact .atom _
  | app _ _ hf hx => exact .app hf hx
  | join _ _ hf hx => exact .join hf hx
  | lam _ hb => exact .lam hb
  | bind _ hb => exact .bind hb
  | unit => exact .unit

theorem live {a next n : Nat} {t t' : Expr n} (h : Marked a t t') (ht : LiveAt next t)
    (ha : a < next) : LiveAt next t' := by
  induction h with
  | var i => exact .var i
  | code c => exact .code c
  | atom x => exact ht
  | app _ _ hf hx => cases ht with | app h₁ h₂ => exact .app (hf h₁) (hx h₂)
  | join _ _ hf hx => cases ht with | join h₁ h₂ => exact .join (hf h₁) (hx h₂)
  | lam _ hb => cases ht with | lam h => exact .lam (hb h)
  | bind _ hb => cases ht with | bind h => exact .bind (hb h)
  | unit => exact .lam (.app (.atom _ ha) (.app (.atom _ ha) (.var 0)))

end Marked

/-- Pointwise marking of argument stacks. -/
abbrev MarkedStack (a : Nat) (xs xs' : List (Expr 0)) : Prop := List.Forall₂ (Marked a) xs xs'

theorem MarkedStack.live {a next : Nat} {xs xs' : List (Expr 0)} (h : MarkedStack a xs xs')
    (hs : LiveStack next xs) (ha : a < next) : LiveStack next xs' := by
  induction h with
  | nil => exact .nil _
  | cons hx _ ih => exact .cons (hx.live hs.head ha) (ih hs.tail)

theorem Marked.foldl {a : Nat} {f f' : Expr 0} {xs xs' : List (Expr 0)} (hf : Marked a f f')
    (hx : MarkedStack a xs xs') : Marked a (xs.foldl Expr.app f) (xs'.foldl Expr.app f') := by
  induction hx generalizing f f' with
  | nil => exact hf
  | cons hy _ ih => exact ih (.app hf hy)

/-- The source head and the target head agree up to marking of their
arguments. -/
structure MarkedHead (a : Nat) (h h' : Head) : Prop where
  binders : h'.binders = h.binders
  atom : h'.atom = h.atom
  args : MarkedStack a h.args h'.args

theorem MarkedHead.refl (a : Nat) (h : Head) : MarkedHead a h h :=
  ⟨rfl, rfl, List.forall₂_same.mpr (fun x _ => Marked.refl a x)⟩

end Hstar.GenericABind
