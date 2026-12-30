module

public import Hstar.Oracle.SourceArithmetic
public import Hstar.Oracle.SourceEncoding
import Hstar.Oracle.SourceTranslation

/-! # Soundness in a model with standard numbers and restricted sets

Comprehension at every finite context suffices for all the inclusion
rules, including substitution by set names. Numerical induction is
ordinary induction in the host theory.
-/

@[expose] public section
namespace Hstar.Power.Omega
open Base

abbrev Domain := (ℕ → Prop) → Prop

def In (A : Domain) : {s : Base} → Val s → Prop
  | num, _ => True
  | sets, x => A x

variable {Γ Δ : Ctx} {s : Base} {k : Kind}

def Assignment (A : Domain) (ρ : Env Γ) := ∀ {s : Base} (i : Var Γ s), In A (ρ i)

theorem Assignment.push {A : Domain} {ρ : Env Γ} {x : Val s} (h : Assignment A ρ) (u : In A x) :
    Assignment A (Power.push ρ x) := by
  intro t i
  cases i
  · exact u
  exact h _

def eval (A : Domain) {Γ : Ctx} {k : Kind} (ρ : Env Γ) : Expr Γ k → Den k
  | .var i => ρ i
  | .zero => (0 : Nat)
  | .succ a => Nat.succ (eval A ρ a)
  | .add a b => Nat.add (eval A ρ a) (eval A ρ b)
  | .mul a b => Nat.mul (eval A ρ a) (eval A ρ b)
  | .eq a b => eval A ρ a = eval A ρ b
  | .mem a b => (eval A ρ b : Nat → Prop) (eval A ρ a)
  | .bot => False
  | .meet a b => (eval A ρ a : Prop) ∧ (eval A ρ b : Prop)
  | .imp a b => (∀ _ : (eval A ρ a : Prop), (eval A ρ b : Prop))
  | .all s p => ∀ x : Val s, In A x → (eval A (push ρ x) p : Prop)
  | .name p => fun x : Nat => (eval A (push (s := num) ρ x) p : Prop)

variable (A : Domain)

theorem eval_ren (p : Expr Γ k) (r : Ren Γ Δ) (ρ : Env Δ) :
    eval A ρ (ren r p) = eval A (fun i => ρ (r i)) p := by
  have liftEnv {Γ Δ : Ctx} (s : Base) (r : Ren Γ Δ) (ρ : Env Δ) (x : Val s) :
      (fun {_} i => push ρ x (upRen s r i) : Env (s :: Γ)) =
      (fun {_} i => push (fun j => ρ (r j)) x i) := by
    funext t i
    cases i <;> rfl
  induction p generalizing Δ <;> simp only [ren, eval, *]

theorem eval_wk (p : Expr Γ k) (ρ : Env Γ) (x : Val s) :
    eval A (push ρ x) (wk s p) = eval A ρ p := eval_ren A p _ _

theorem eval_sub (p : Expr Γ k) (σ : Sub Γ Δ) (ρ : Env Δ) :
    eval A ρ (sub σ p) = eval A (fun i => eval A ρ (σ i)) p := by
  have liftEnv {Γ Δ : Ctx} (s : Base) (σ : Sub Γ Δ) (ρ : Env Δ) (x : Val s) :
      (fun {_} i => eval A (push ρ x) (upSub s σ i) : Env (s :: Γ)) =
      (fun {_} i => push (fun j => eval A ρ (σ j)) x i) := by
    funext t i
    cases i
    · rfl
    · exact eval_wk A _ _ _
  induction p generalizing Δ <;> simp only [sub, eval, *]

theorem eval_at (p : Expr (s :: Γ) k) (a : Term Γ s) (ρ : Env Γ) :
    eval A ρ (atTerm p a) = eval A (push ρ (eval A ρ a)) p := by
  have h : (fun {_} i => eval A ρ (plug a i) : Env (s :: Γ)) = (fun {_} i => push ρ (eval A ρ a) i) := by
    funext t i
    cases i <;> rfl
  rw [atTerm, eval_sub, h]

theorem eval_num (a : Term Γ num) (ρ : Env Γ) : eval A ρ a = Power.eval ρ a := by
  cases a with
  | var => rfl
  | zero => rfl
  | succ a => rw [eval,Power.eval,eval_num a]
  | add a b | mul a b => rw [eval,Power.eval,eval_num a,eval_num b]

def Comprehension :=
  ∀ {Γ : Ctx} (p : Pred (num :: Γ)) (ρ : Env Γ), Assignment A ρ →
    A (fun n : ℕ => eval A (push (s := num) ρ n) p)

theorem Comprehension.term {A : Domain} {ρ : Env Γ} (hA : Comprehension A)
    (hρ : Assignment A ρ) (a : Term Γ s) : In A (eval A ρ a) := by
  cases s
  · trivial
  cases a with
  | var i => exact hρ i
  | name p => exact hA p ρ hρ

abbrev Holds (ρ : Env Γ) (p : Pred Γ) : Prop := eval A ρ p

theorem extn_eval (a : Term Γ sets) (ρ : Env Γ) (n : Nat) :
    Holds A (push (s := num) ρ n) (extn a) ↔ (eval A ρ a : Nat → Prop) n := by
  unfold Holds extn; rw [eval, eval_wk]
  rfl

theorem sound {l : Scope} (hA : Comprehension A) {p q : Pred Γ} (d : Inc l p q) (ρ : Env Γ) (hρ : Assignment A ρ) :
    Holds A ρ p → Holds A ρ q := by
  induction d with
  | refl => exact id
  | cut _ _ i j => exact fun h => j ρ hρ (i ρ hρ h)
  | high => exact fun _ => id
  | low => exact False.elim
  | left => exact And.left
  | right => exact And.right
  | glb _ _ i j => exact fun h => ⟨i ρ hρ h, j ρ hρ h⟩
  | curry _ i => exact fun h k => i ρ hρ ⟨h,k⟩
  | uncurry _ i => exact fun h => i ρ hρ h.1 h.2
  | classical => exact Classical.byContradiction
  | pull σ _ i =>
    unfold Holds
    rw [eval_sub, eval_sub]
    exact i (fun j => eval A ρ (σ j)) (fun j => hA.term hρ (σ j))
  | changeBase r _ i =>
    unfold Holds
    rw [eval_ren, eval_ren]
    exact i (fun j => ρ (r j)) (fun j => hρ (r j))
  | lift s _ i =>
    unfold Holds
    rw [wk, wk, eval_ren, eval_ren]
    exact i (fun j => ρ (.there j)) (fun j => hρ (.there j))
  | rightAdj _ i =>
    intro h x hx
    apply i _ (hρ.push hx)
    unfold Holds
    rw [eval_wk]
    exact h
  | specialize p a =>
    unfold Holds
    rw [eval_at]
    exact fun h => h (eval A ρ a) (hA.term hρ a)
  | @counit Γ s p =>
    let tail : Env Γ := fun i => ρ (.there i)
    have he : (fun {_} i => push tail (ρ (.here (s := s))) i) = (fun {t} (i : Var (s :: Γ) t) => ρ i) := by
      funext t i
      cases i <;> rfl
    unfold Holds
    rw [wk, eval_ren]
    intro h
    exact (congrArg (fun e : Env _ => Holds A e p) he).mp (h (ρ .here) (hρ .here))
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
    intro _ hz hs n hn
    clear hn
    apply (extn_eval A a ρ n).mpr
    induction n with
    | zero => exact hz
    | succ n ih =>
      have h := hs n trivial ((extn_eval A a ρ n).mpr ih)
      change Holds A (push (s := num) ρ n) (.mem (.succ head) (wk num a)) at h
      simp only [Holds, eval, eval_wk] at h
      exact h

theorem source {p : Source.Formula Γ} (hA : Comprehension A)
    (d : Source.Proof [] p) (ρ : Env Γ) (hρ : Assignment A ρ) :
    Holds A ρ p.encode :=
  sound A hA (interpretZ2 d.compile) ρ hρ id

end Hstar.Power.Omega
