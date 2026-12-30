module

public import Hstar.Oracle.CompletedInduction
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Single word premises for an invariant of the least fixed point
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace WordFix
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "J" => embed (Algebra.denote Term.j)
/-- Composition words in a strict projection and an arbitrary step. -/
inductive Word where
  | unit
  | proj (rest : Word)
  | step (rest : Word)
  deriving DecidableEq, Repr

structure Strict (p : Completion) : Prop where
  zero : app p BOT = BOT
  idem : ∀ x, app p (app p x) = app p x

def Goal (p u : Completion) := app p (app Y u) = app Y u

namespace Word

def run (p u : Completion) : Word → Completion
  | .unit => I
  | .proj w => comp p (w.run p u)
  | .step w => comp u (w.run p u)

/-- No occurrences of the step. -/
def pure : Word → Bool
  | .unit => true
  | .proj w => w.pure
  | .step _ => false

/-- All steps occur to the left of all projections. -/
def ordered : Word → Bool
  | .unit => true
  | .proj w => w.pure
  | .step w => w.ordered

def test : Word → Word → Bool
  | .unit, .unit | .proj _, .proj _ | .step _, .step _ => false
  | .unit, _ | _, .unit => true
  | .proj a, .step b | .step b, .proj a => a.pure || b.ordered

def testLe : Word → Word → Bool
  | .step _, .unit => true
  | .step _, .proj b => b.pure
  | _, _ => false

variable {p u : Completion}

theorem strict_goal (h : Strict p) (z : app u BOT ≤ BOT) : Goal p u := by
  rw [Goal,le_antisymm (Y_le z) (embed_bot_le _),h.zero]

theorem pure_at (a : Word) (h : a.pure) {x : Completion} (d : app p x = x) :
    app (a.run p u) x = x := by
  induction a with
  | unit => exact identity_apply _
  | proj a ih => rw [run,comp_apply,ih h,d]
  | step => contradiction

theorem ordered_at (a : Word) (h : a.ordered) {n : ℕ} (d : app p (iter u n) = iter u n) :
    ∃ m, n ≤ m ∧ app (a.run p u) (iter u n) = iter u m := by
  induction a with
  | unit => exact ⟨n,le_rfl,identity_apply _⟩
  | proj a => exact ⟨n,le_rfl,pure_at (.proj a) h d⟩
  | step a ih =>
    obtain ⟨m,l,e⟩ := ih h
    refine ⟨m+1,Nat.le_succ_of_le l,?_⟩
    rw [run,comp_apply,e,iter]

theorem cofinal (e : ∀ n, ∃ m, n ≤ m ∧ app p (iter u m) = iter u m) : Goal p u := by
  have mono : Monotone (iter u) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact embed_bot_le _
    | succ n ih => exact app_mono le_rfl ih
  refine le_antisymm (app_Y_le fun n => ?_) ?_
  · obtain ⟨m,l,h⟩ := e n
    exact ((app_mono le_rfl (mono l)).trans_eq h).trans (iter_le ..)
  conv_lhs => rw [← identity_apply (app Y u)]
  apply app_Y_le
  intro n
  obtain ⟨m,l,h⟩ := e n
  rw [identity_apply]
  exact (mono l).trans (h.ge.trans (app_mono le_rfl (iter_le ..)))

theorem advance (h : Strict p) {b : Word} (d : b.ordered)
    (e : ∀ x, app p (app u (app (b.run p u) x)) = app u (app (b.run p u) x)) : Goal p u := by
  apply cofinal
  intro n
  induction n with
  | zero => exact ⟨0,le_rfl,h.zero⟩
  | succ n ih =>
    obtain ⟨m,l,z⟩ := ih
    obtain ⟨k,j,q⟩ := b.ordered_at d z
    refine ⟨k+1,Nat.succ_le_succ (l.trans j),?_⟩
    simpa only [q,iter] using e (iter u m)

end Word

end WordFix

end Hstar.Observation.Completion
