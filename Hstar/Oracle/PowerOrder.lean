module

public import Hstar.Oracle.PowerSyntax
public import Hstar.Oracle.DomainGuard

/-! # Entailment by order, with a power object for the natural numbers

The two directions of membership beta and the ability to specialize a
quantifier at a name are the new principles. Induction concerns membership
in a single set. All proof objects are finite.
-/

@[expose] public section
namespace Hstar.Power
open Base

variable {Γ : Ctx} {s : Base}
def one : Pred Γ := .imp .bot .bot
def neg (p : Pred Γ) := p.imp .bot
def someOf (s : Base) (p : Pred (s :: Γ)) := neg (.all s (neg p))
def iffOf (p q : Pred Γ) := (p.imp q).meet (q.imp p)
def head : Term (s :: Γ) s := .var .here

/-- The extension of a set as a predicate in the enlarged context. -/
def extn (a : Term Γ sets) : Pred (num :: Γ) := .mem head (wk num a)

def inductionLaw (a : Term Γ sets) : Pred Γ :=
  .imp (.mem .zero a) (.imp (.all num (.imp (extn a) (.mem (.succ head) (wk num a))))
    (.all num (extn a)))

inductive Scope where
  | arithmetic | full

/-- Arithmetical formulas may have free set parameters. -/
def arith {Γ : Ctx} : Pred Γ → Bool
  | .eq _ _ | .bot | .mem _ (.var _) => true
  | .imp a b | .meet a b => arith a && arith b
  | .all num p => arith p
  | .all sets _ | .mem _ (.name _) => false

def Allowed (l : Scope) (p : Pred Γ) : Prop :=
  match l with
  | .arithmetic => arith p = true
  | .full => True

variable {l : Scope}

/-- A finite calculus of inclusions. The first argument is the hypothesis. -/
inductive Inc (l : Scope) : {Γ : Ctx} → Pred Γ → Pred Γ → Type where
  | refl {Γ : Ctx} (p : Pred Γ) : Inc l p p
  | cut {Γ : Ctx} {p q r : Pred Γ} : Inc l p q → Inc l q r → Inc l p r
  | high {Γ : Ctx} (p : Pred Γ) : Inc l p one
  | low {Γ : Ctx} (p : Pred Γ) : Inc l .bot p
  | left {Γ : Ctx} (p q : Pred Γ) : Inc l (.meet p q) p
  | right {Γ : Ctx} (p q : Pred Γ) : Inc l (.meet p q) q
  | glb {Γ : Ctx} {p q r : Pred Γ} : Inc l p q → Inc l p r → Inc l p (.meet q r)
  | curry {Γ : Ctx} {p q r : Pred Γ} : Inc l (.meet p q) r → Inc l p (.imp q r)
  | uncurry {Γ : Ctx} {p q r : Pred Γ} : Inc l p (.imp q r) → Inc l (.meet p q) r
  | classical {Γ : Ctx} (p : Pred Γ) : Inc l (neg (neg p)) p
  | pull {Γ Δ : Ctx} (σ : Sub Γ Δ) {p q : Pred Γ} : Inc l p q → Inc l (sub σ p) (sub σ q)
  | changeBase {Γ Δ : Ctx} (r : Ren Γ Δ) {p q : Pred Γ} : Inc l p q → Inc l (ren r p) (ren r q)
  | lift {Γ : Ctx} (s : Base) {p q : Pred Γ} : Inc l p q → Inc l (wk s p) (wk s q)
  | rightAdj {Γ : Ctx} {s : Base} {p : Pred Γ} {q : Pred (s :: Γ)} : Inc l (wk s p) q → Inc l p (.all s q)
  | specialize {Γ : Ctx} {s : Base} (p : Pred (s :: Γ)) (a : Term Γ s) : Inc l (.all s p) (atTerm p a)
  | counit {Γ : Ctx} {s : Base} (p : Pred (s :: Γ)) : Inc l (wk s (.all s p)) p
  | betaL {Γ : Ctx} (p : Pred (num :: Γ)) : Allowed l p → Inc l (extn (.name p)) p
  | betaR {Γ : Ctx} (p : Pred (num :: Γ)) : Allowed l p → Inc l p (extn (.name p))
  | eqRefl {Γ : Ctx} (a : Term Γ num) : Inc l one (.eq a a)
  | replace {Γ : Ctx} (a b : Term Γ num) (p : Pred (num :: Γ)) :
      Inc l (.meet (.eq a b) (atTerm p b)) (atTerm p a)
  | disjoint {Γ : Ctx} (a : Term Γ num) : Inc l (.eq (.succ a) .zero) .bot
  | injective {Γ : Ctx} (a b : Term Γ num) : Inc l (.eq (.succ a) (.succ b)) (.eq a b)
  | addZ {Γ : Ctx} (a : Term Γ num) : Inc l one (.eq (.add a .zero) a)
  | addS {Γ : Ctx} (a b : Term Γ num) : Inc l one (.eq (.add a (.succ b)) (.succ (.add a b)))
  | mulZ {Γ : Ctx} (a : Term Γ num) : Inc l one (.eq (.mul a .zero) .zero)
  | mulS {Γ : Ctx} (a b : Term Γ num) : Inc l one (.eq (.mul a (.succ b)) (.add (.mul a b) a))
  | induct {Γ : Ctx} (a : Term Γ sets) : Inc l one (inductionLaw a)

abbrev Holds (ρ : Env Γ) (p : Pred Γ) : Prop := eval ρ p

theorem extn_eval (a : Term Γ sets) (ρ : Env Γ) (n : Nat) :
    Holds (push (s := num) ρ n) (extn a) ↔ (eval ρ a : Nat → Prop) n := by
  unfold Holds extn; rw [eval, eval_wk]
  rfl

theorem Inc.sound {p q : Pred Γ} (d : Inc l p q) (ρ : Env Γ) :
    Holds ρ p → Holds ρ q := by
  induction d with
  | refl => exact id
  | cut _ _ i j => exact fun h => j ρ (i ρ h)
  | high => exact fun _ => id
  | low => exact False.elim
  | left => exact And.left
  | right => exact And.right
  | glb _ _ i j => exact fun h => ⟨i ρ h, j ρ h⟩
  | curry _ i => exact fun h k => i ρ ⟨h,k⟩
  | uncurry _ i => exact fun h => i ρ h.1 h.2
  | classical => exact Classical.byContradiction
  | pull _ _ i =>
    unfold Holds
    rw [eval_sub, eval_sub]
    exact i _
  | changeBase _ _ i =>
    unfold Holds
    rw [eval_ren, eval_ren]
    exact i _
  | lift s _ i =>
    unfold Holds
    rw [wk, wk, eval_ren, eval_ren]
    exact i _
  | rightAdj _ i =>
    intro h x
    apply i
    unfold Holds
    rw [eval_wk]
    exact h
  | specialize p a =>
    unfold Holds
    rw [eval_at]
    exact fun h => h (eval ρ a)
  | @counit Γ s p =>
    let tail : Env Γ := fun i => ρ (.there i)
    have he : (fun {_} i => push tail (ρ (.here (s := s))) i) = (fun {t} (i : Var (s :: Γ) t) => ρ i) := by
      funext t i
      cases i <;> rfl
    unfold Holds
    rw [wk, eval_ren]
    intro h
    exact (congrArg (fun e : Env _ => Holds e p) he).mp (h (ρ .here))
  | @betaL Γ p _ | @betaR Γ p _ =>
    let tail : Env Γ := fun i => ρ (.there i)
    have he : (fun {_} i => push tail (ρ (.here (s := num))) i) = (fun {t} (i : Var (num :: Γ) t) => ρ i) := by
      funext t i
      cases i <;> rfl
    simp only [Holds, extn, head, wk, eval_ren, eval]
    unfold tail at he; rw [he]; exact id
  | eqRefl => exact fun _ => rfl
  | replace a b p =>
    simp only [Holds, eval, eval_at]
    intro h; rw [h.1]; exact h.2
  | disjoint => exact Nat.succ_ne_zero _
  | injective => exact Nat.succ.inj
  | addZ => exact fun _ => rfl
  | addS => exact fun _ => rfl
  | mulZ => exact fun _ => rfl
  | mulS => exact fun _ => rfl
  | induct a =>
    intro _ hz hs n
    apply (extn_eval a ρ n).mpr
    induction n with
    | zero => exact hz
    | succ n ih =>
      have h := hs n ((extn_eval a ρ n).mpr ih)
      change Holds (push (s := num) ρ n) (.mem (.succ head) (wk num a)) at h
      simp only [Holds, eval, eval_wk] at h
      exact h

open Observation Completion

/-- A numerical section, with any remaining set parameters held fixed. -/
noncomputable def sectionClass (ρ : Env Γ) (p : Pred (num :: Γ)) : Completion :=
  app (embed (classifyEnum DiscreteTestable.nat))
    (domStates DiscreteTestable.nat.toTestable (fun n => Holds (push (s := num) ρ n) p))

theorem section_le_iff (ρ : Env Γ) (p q : Pred (num :: Γ)) :
    sectionClass ρ p ≤ sectionClass ρ q ↔
      ∀ n : Nat, Holds (push (s := num) ρ n) p → Holds (push (s := num) ρ n) q :=
  ((classifies_domStates DiscreteTestable.nat _).le_iff
    (classifies_domStates DiscreteTestable.nat _)).symm

theorem Inc.section_le {p q : Pred (num :: Γ)} (d : Inc l p q) (ρ : Env Γ) :
    sectionClass ρ p ≤ sectionClass ρ q :=
  (section_le_iff ρ p q).mpr fun _ => d.sound _

end Hstar.Power
