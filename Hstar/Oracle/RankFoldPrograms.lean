module

public import Hstar.Oracle.MergeLevels
import Hstar.Oracle.AuditPrograms

/-! # Rank alignment by Church iteration

The same numeral computes the old rank label, an adjacent pair of
conjunctions, or a sequence of promotions. Each iteration step uses
only the computation laws for substitution and constants.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.RankFold
open Hstar.Algebra
open DataTerms (curry)
open Formal (first second push pointwise)
open Audit (act compose pushed fst_at snd_at shared)
variable {D : Type*} [CombinatoryAlgebra D]
local notation "v(" t ")" => (Algebra.denote t : D)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def start := Term.k ▹ Term.identity
def next := Term.s ▹ Term.b

def number : ℕ → Term
  | 0 => start
  | n + 1 => next ▹ number n

def label : ℕ → Term
  | 0 => .identity
  | n + 1 => Term.k ▹ label n

theorem iterate (x : ℕ → D) (f : Term) (h : ∀ i, v(f) ⬝ x i = x (i + 1)) (n : ℕ) :
    v(number n) ⬝ v(f) ⬝ x 0 = x n := by
  induction n with
  | zero => rw [number,start,act,Algebra.k_apply,Algebra.identity_apply]
  | succ n ih => rw [number,act,next,act,Algebra.s_apply,Algebra.b_apply,ih,h]

theorem label_at (n : ℕ) :
    v(number n) ⬝ v(.k) ⬝ v(.identity) = v(label n) :=
  iterate (fun i => v(label i)) .k (fun _ => rfl) _

theorem add_at (m n : ℕ) :
    v(number n) ⬝ v(next) ⬝ v(number m) = v(number (m + n)) :=
  iterate (fun i => v(number (m + i))) next (fun _ => rfl) _

/-- Advance a pair of consecutive numerals, starting at two copies of zero. -/
def priorStep := push second (next ◆ second)
def priorPair := Term.pair ▹ start ▹ start
def prior := first ◆ (Term.box ▹ priorPair) ◆ (Term.box ▹ priorStep)

theorem prior_at (n : ℕ) : v(prior) ⬝ v(number n) = v(number (n - 1)) := by
  let x := fun i => v(.pair) ⬝ v(number (i - 1)) ⬝ v(number i)
  have h (i : ℕ) : v(priorStep) ⬝ x i = x (i + 1) := by
    rw [priorStep,pushed,compose]
    simp only [x,snd_at,Nat.add_sub_cancel]
    rfl
  rw [prior,compose,compose,act,act,Term.box,act,Algebra.c_apply,
    Algebra.identity_apply,Algebra.c_apply,Algebra.identity_apply]
  change v(first) ⬝ (v(number n) ⬝ v(priorStep) ⬝ x 0) = _
  rw [iterate x priorStep h]
  exact fst_at _ _

theorem sub_at (m n : ℕ) :
    v(number n) ⬝ v(prior) ⬝ v(number m) = v(number (m - n)) := by
  apply iterate (fun i => v(number (m - i)))
  intro i
  rw [prior_at, Nat.sub_sub]

theorem max_at (m n : ℕ) :
    v(number n) ⬝ v(prior) ⬝ v(number m) ⬝ v(next) ⬝ v(number n) =
      v(number (max m n)) := by
  rw [sub_at,add_at,show n + (m - n) = max m n by omega]

def lift :=
  let x := pointwise (first ◆ first) (first ◆ second)
  let y := pointwise (second ◆ first) (second ◆ second)
  curry ◆ curry ◆ (Term.c ▹ Term.s ▹ y) ◆ (Term.c ▹ Term.b ▹ x)

theorem lift_at (f : Term) : v(lift) ⬝ v(f) = v(Merge.lift f) := by
  simp only [lift,compose,act,Algebra.c_apply]
  rfl

/-- The two components at step `n` combine values at ranks `n` and `n + 1`. -/
def advance := push second (lift ◆ lift ◆ first)
def adjacent := Term.pair ▹ Merge.zero ▹ Merge.one

theorem same_at (n : ℕ) :
    v(first) ⬝ (v(number n) ⬝ v(advance) ⬝ v(adjacent)) = v(Merge.same n) := by
  let x := fun i => v(.pair) ⬝ v(Merge.same i) ⬝ v(Merge.same (i + 1))
  have h (i : ℕ) : v(advance) ⬝ x i = x (i + 1) := by
    rw [advance,pushed,compose,compose]
    simp only [x,snd_at,fst_at,lift_at]
    rfl
  change v(first) ⬝ (v(number n) ⬝ v(advance) ⬝ x 0) = _
  rw [iterate x advance h]
  exact fst_at _ _

/-- Compose the current promotion with the accumulated padding. -/
def raise := push (Term.b ◆ first) (pointwise (Term.b ◆ first) second)

theorem promote_at (n : ℕ) :
    v(number n) ⬝ v(.b) ⬝ v(Merge.promoteBase) = v(Merge.promoteOne n) :=
  iterate (fun i => v(Merge.promoteOne i)) .b (fun _ => rfl) _

theorem pad_at (n k : ℕ) :
    v(second) ⬝ (v(number k) ⬝ v(raise) ⬝
      (v(.pair) ⬝ (v(number n) ⬝ v(.b) ⬝ v(Merge.promoteBase)) ⬝ v(.identity))) =
        v(Merge.pad k n) := by
  let x := fun i => v(.pair) ⬝ v(Merge.promoteOne (n + i)) ⬝ v(Merge.pad i n)
  have h (i : ℕ) : v(raise) ⬝ x i = x (i + 1) := by
    rw [raise,pushed,shared,compose]
    simp only [x,snd_at,fst_at]
    rfl
  rw [promote_at]
  change v(second) ⬝ (v(number k) ⬝ v(raise) ⬝ x 0) = _
  rw [iterate x raise h]
  exact snd_at _ _

end Hstar.Observation.Completion.Reflection.RankFold
