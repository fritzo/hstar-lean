module

import Hstar.Oracle.SequentLogic
public import Hstar.Oracle.FirstOrderPrograms
public import Hstar.Oracle.SequentQuotient
import Mathlib.Order.Filter.Finite

/-! # First-order reasoning in a countable sequent frame

An unprovable implication has a counterexample on the quotient of
program names. Thus semantic implications between finite axiom packages
can be used inside the nine logical rules and equality.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Sequent Sequent.Forcing Filter
variable {U : Type} [Frame U] {n : Nat}
local notation "B" => basis U
local notation "tl" => (Shallow.Basis.tl B)
local infixr:70 " ◆ " => (Shallow.Basis.dot B)
variable (lit : Term → U) {r : Cell U → Cell U → Prop} (w : Chain r)

def quotientOps : Ops w.Domain :=
  ⟨fun t => w.name (.const (lit t)),fun t => w.post (lit t),w.ap⟩

def sample (v : Fin n → Name U) (k : ℕ) : Fin n → U := fun i => v i k

theorem samples (v : Fin n → Name U) :
    ∀ᶠ k in atTop, sample v (k + 1) = fun i => sample v k i ◆ tl := by
  apply Eventually.mono (p := fun k => ∀ i, v i (k + 1) = v i k ◆ tl) _ fun _ h => funext h
  exact eventually_all.mpr fun i => (v i).step

theorem coherent (v : Fin n → Name U) (p : Form n) :
    Coherent (fun k => p.read lit (sample v k)) :=
  (samples v).mono fun k h => by simp only [h,Form.pull]

def evaluate (v : Fin n → Name U) (x : Exp n) : Name U where
  atStage k := x.run (sections lit) (sample v k)
  step := (samples v).mono fun k h => by simp only [h,Exp.pull]

theorem eval_eq (v : Fin n → Name U) (x : Exp n) :
    w.name (evaluate lit v x) = x.run (quotientOps lit w) (w.name ∘ v) := by
  induction x with
  | var => rfl
  | lit => rfl
  | post _ _ ih => rw [Exp.run,← ih]; rfl
  | ap _ _ ih jh => rw [Exp.run,← ih,← jh]; rfl

theorem truth (v : Fin n → Name U) (p : Form n) :
    w.Has (fun k => p.read lit (sample v k)) ↔ p.holds (quotientOps lit w) (w.name ∘ v) := by
  induction p with
  | eq x y =>
    rw [Form.holds,← eval_eq,← eval_eq,Chain.same]
    rfl
  | neg p ih =>
    simp only [Form.holds,Form.read]
    exact (w.neg (coherent lit v p)).trans (not_congr (ih v))
  | meet p q ih jh =>
    simp only [Form.holds,Form.read]
    exact (w.meet _ _).trans (and_congr (ih v) (jh v))
  | @all n p ih =>
    have e : ∀ᶠ k in atTop, p.read lit (extend (sample v (k + 1))) =
        (p.read lit (extend (sample v k))).pull ((B).lift tl) := by
      apply (samples v).mono
      intro k h
      rw [Form.pull,h]
      congr 1
      funext i
      cases i using Fin.cases with
      | zero => exact ((B).fst _ _).symm
      | succ i =>
        change ((sample v k i ◆ tl) ◆ tl) = (sample v k i ◆ tl) ◆ (B).lift tl
        rw [(B).assoc,(B).assoc,Shallow.Basis.lift,(B).tl_push]
    have j := w.all (p := fun k => p.read lit (extend (sample v k))) e
    have step (x : Name U) :
        w.Has (fun i => (p.read lit (extend (sample v i))).pull ((B).plug (x i))) ↔
          p.holds (quotientOps lit w) (Fin.cases (w.name x) (w.name ∘ v)) := by
      have a : w.name ∘ (Fin.cases x v : Fin (n + 1) → Name U) =
          Fin.cases (w.name x) (w.name ∘ v) := by
        funext i
        cases i using Fin.cases <;> rfl
      have b (i : ℕ) : sample (Fin.cases x v : Fin (n + 1) → Name U) i =
          Fin.cases (x i) (sample v i) := by
        funext k
        cases k using Fin.cases <;> rfl
      simp only [Form.plug,← a,← ih,b]
    simp only [Form.read,Form.holds]
    refine j.trans ⟨fun h t => ?_,fun h x => (step x).mpr (h _)⟩
    induction t using Quotient.inductionOn with
    | _ x => exact (step x).mp (h x)

theorem initial (v : Fin n → U) (p : Form n) (h : r (w.ctx 0) (p.read lit v)) :
    p.holds (quotientOps lit w) (w.name ∘ fun i => Name.atTime 0 (v i)) := by
  let u := fun i => Name.atTime 0 (v i)
  apply (truth lit w u p).mp
  apply w.keep (k := 0)
  · intro k _
    simp only [Form.pull]
    congr 1
  rw [show sample u 0 = v from funext fun _ => Name.display ..]
  exact h

variable [Countable (Cell U)]

theorem consequence (c : Logic r) (v : Fin n → U) {p q : Form n}
    (h : ∀ (a : Chain r) (u : Fin n → a.Domain),
      p.holds (quotientOps lit a) u → q.holds (quotientOps lit a) u) :
    r (p.read lit v) (q.read lit v) := by
  apply c.reductio
  by_contra k
  obtain ⟨a,i⟩ := start c k
  have j := initial lit a v (p.meet q.neg) (by rw [i,Form.read,Form.read]; exact c.refl _)
  exact j.2 (h a _ j.1)

end Hstar.Observation.Completion.Reflection.FirstOrder
