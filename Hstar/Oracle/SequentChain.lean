module

import Hstar.Oracle.SequentLogic
public import Hstar.Oracle.SequentEquality
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Basic.Countable.Basic

/-! # Counterexamples inside a countable sequent algebra

Every stage introduces one fresh variable. Only universal challenges
are scheduled. A failed challenge receives a fresh counterexample.
A constant challenge suffices to decide any given formula.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Sequent.Forcing
open Filter
variable {U : Type} [Frame U]
local notation "B" => basis U
local notation "hd" => (Shallow.Basis.hd B)
local notation "tl" => (Shallow.Basis.tl B)
local notation "Q" => Cell U
local notation "F" => absurdQ U
local notation "pack" => repack U
variable {r : Cell U → Cell U → Prop} (c : Logic r)

structure Chain (r : Cell U → Cell U → Prop) where
  logic : Logic r
  ctx : ℕ → Q
  good : ∀ i, ¬ r (ctx i) F
  step : ∀ i, r (ctx (i + 1)) ((ctx i).pull tl)
  offered : ∀ a : ℕ → Q, (∀ᶠ i in atTop, a (i + 1) = (a i).pull ((B).lift tl)) →
    ∃ᶠ i in atTop, r (ctx i) (a i).all ∨ r (ctx (i + 1)) ((a i).pull pack).neg

include c in
theorem advance {p : Q} (h : ¬ r p F) (q : Q) :
    ∃ t, ¬ r t F ∧ r t (p.pull tl) ∧ (r p q.all ∨ r t (q.pull pack).neg) := by
  by_cases i : r p q.all
  · refine ⟨_,?_,c.refl _,.inl i⟩
    intro j
    have e := c.pull j ((B).plug hd)
    rw [Cell.pull_pull,Shallow.Basis.plug,(B).tl_push,pull_id,fail_pull] at e
    exact h e
  exact ⟨_,fun k => i ((c.universal ..).mpr (c.reductio k)),c.left _ _,.inr (c.right _ _)⟩

def further (q : Q) : ℕ → Q
  | 0 => q
  | n + 1 => (further q n).pull ((B).lift tl)

theorem schedule [Countable (Cell U)] :
    ∃ task : ℕ → Q, ∀ a : ℕ → Q, (∀ᶠ i in atTop, a (i + 1) = (a i).pull ((B).lift tl)) →
      ∃ᶠ i in atTop, task i = a i := by
  let _ : Nonempty (Cell U) := ⟨F⟩
  obtain ⟨f,h⟩ := exists_surjective_nat (ℕ × Cell U)
  refine ⟨fun i => further (f i.unpair.1).2 (i - (f i.unpair.1).1),fun a e => ?_⟩
  obtain ⟨k,d⟩ := eventually_atTop.mp e
  have j (n : ℕ) : further (a k) n = a (k + n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.add_succ k n,d _ (Nat.le_add_right _ _),further,ih]
  obtain ⟨i,m⟩ := h (k,a k)
  apply frequently_atTop.mpr
  intro b
  have t := Nat.right_le_pair i (b + k)
  refine ⟨_,le_trans (Nat.le_add_right b k) t,?_⟩
  simp only [Nat.unpair_pair,m,j,Nat.add_sub_of_le (le_trans (Nat.le_add_left k b) t)]

include c in
theorem start [Countable (Cell U)] {p : Q} (h : ¬ r p F) :
    ∃ w : Chain r, w.ctx 0 = p := by
  obtain ⟨task,hit⟩ := schedule (U := U)
  let f : ℕ → {a // ¬ r a F} := Nat.rec ⟨p,h⟩ (fun i a =>
    ⟨(advance c a.2 (task i)).choose,(advance c a.2 (task i)).choose_spec.1⟩)
  refine ⟨⟨c,fun i => (f i).val,fun i => (f i).2,
    fun i => (advance c (f i).2 (task i)).choose_spec.2.1,fun a j => ?_⟩,rfl⟩
  apply (hit a j).mono
  intro i u
  rw [← u]
  exact (advance c (f i).2 (task i)).choose_spec.2.2

def Coherent (p : ℕ → Q) := ∀ᶠ i in atTop, p (i + 1) = (p i).pull tl

namespace Chain
variable (w : Chain r)

def Has (p : ℕ → Q) := ∀ᶠ i in atTop, r (w.ctx i) (p i)

theorem keep {p : ℕ → Q} {k : ℕ} (e : ∀ i ≥ k, p (i + 1) = (p i).pull tl)
    (h : r (w.ctx k) (p k)) : w.Has p := by
  apply eventually_atTop.mpr
  refine ⟨k,fun i t => ?_⟩
  induction i, t using Nat.le_induction with
  | base => exact h
  | succ n j ih => rw [e _ j]; exact w.logic.trans (w.step n) (w.logic.pull ih tl)

theorem neg {p : ℕ → Q} (e : Coherent p) : w.Has (fun i => (p i).neg) ↔ ¬ w.Has p := by
  refine ⟨fun h k => ?_,fun h => ?_⟩
  · obtain ⟨i,j,l⟩ := (h.and k).exists
    exact w.good i (w.logic.trans (w.logic.pair j l) (w.logic.clash _))
  have g := w.offered (fun i => (p i).pull tl) (by
    apply e.mono
    intro i j
    rw [j,Cell.pull_pull,Cell.pull_pull,Shallow.Basis.lift,(B).tl_push])
  obtain ⟨k,s⟩ := eventually_atTop.mp e
  obtain ⟨i,j,d⟩ := frequently_atTop.mp g k
  rcases d with l | l
  · have a := w.logic.atTerm l hd
    rw [Cell.pull_pull,Shallow.Basis.plug,(B).tl_push,pull_id] at a
    exact (h (w.keep (fun _ u => s _ (j.trans u)) a)).elim
  apply w.keep (k := i + 1)
  · intro n u
    rw [s n (le_trans (Nat.le_succ_of_le j) u),neg_pull]
  rw [s i j]
  rwa [Cell.pull_pull,show (B).dot tl pack = tl from (B).snd _ _] at l

end Chain
end Hstar.Observation.Completion.Reflection.Sequent.Forcing
