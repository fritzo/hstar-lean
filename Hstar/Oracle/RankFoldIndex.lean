module

public import Hstar.Oracle.RankFoldPrograms
public import Hstar.Oracle.BoardBlend

/-! # A unary list of iterators instead of a table of rank pairs

Every conclusion uses the original program labels and conjunctions.
Computing them from the iterators needs only the substitution and
constant combinator laws in the quotient.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.RankFold
open Reflection.Finite (Alphabet Program code)
open Board (arrange stage)
open Formal (first second)
open Hstar.Algebra
local infixl:70 " ▹ " => Finite.ap
local infixl:70 " •ₜ " => Term.app
variable {a : Alphabet}
local notation "U" => Program a

structure Computes (a : Alphabet) : Prop where
  s : ∀ x y z : Program a, code a .s ▹ x ▹ y ▹ z = x ▹ z ▹ (y ▹ z)
  k : ∀ x y : Program a, code a .k ▹ x ▹ y = x

@[instance_reducible] def Computes.model (h : Computes a) : CombinatoryAlgebra (Program a) where
  app := Finite.ap
  s := code a .s
  k := code a .k
  j := code a .j
  app_s := h.s
  app_k := h.k

theorem Computes.run (h : Computes a) (x : Term) :
    @Algebra.denote (Program a) h.model x = code a x := by
  let _ := h.model
  induction x with
  | s | k | j => rfl
  | app f x i j =>
    rw [Algebra.denote,i,j]
    rfl

theorem Computes.equal (h : Computes a) (x y : Term)
    (e : ∀ {D : Type} [CombinatoryAlgebra D], (denote x : D) = denote y) : code a x = code a y := by
  rw [← h.run,← h.run]
  exact @e (Program a) h.model

inductive Count : U → Prop where
  | zero : Count (code a start)
  | succ {x : U} : Count x → Count (code a next ▹ x)

def numeral (a : Alphabet) (n : ℕ) := code a (number n)

theorem count (a : Alphabet) (n : ℕ) : Count (numeral a n) := by
  induction n with
  | zero => exact .zero
  | succ _ ih => exact .succ ih

theorem Count.read {x : U} (h : Count x) : ∃ n, x = numeral a n := by
  induction h with
  | zero => exact ⟨0,rfl⟩
  | succ _ ih =>
    obtain ⟨n,rfl⟩ := ih
    exact ⟨n + 1,rfl⟩

def index (x : U) := x ▹ code a .k ▹ code a .identity

def minus (x y : U) := y ▹ code a prior ▹ x

def higher (x y : U) := minus x y ▹ code a next ▹ y

def combine (x : U) := code a first ▹ (x ▹ code a advance ▹ code a adjacent)

def pad (x k : U) :=
  let b := x ▹ code a .b ▹ code a Merge.promoteBase
  code a second ▹ (k ▹ code a raise ▹ (code a .pair ▹ b ▹ code a .identity))

def conjunction (x y : U) :=
  let z := higher x y
  arrange (pad x (minus y x)) (pad y (minus x y)) (combine z)

variable (h : Computes a)

theorem label_eq (a : Alphabet) (m : ℕ) : code a (label m) = stage a m := by
  induction m with
  | zero => rfl
  | succ _ ih => exact congrArg Board.mark ih

include h

theorem index_at (m : ℕ) : index (numeral a m) = stage a m := by
  rw [← label_eq]
  exact h.equal (number m •ₜ Term.k •ₜ Term.identity) (label m) (by intro D _; exact label_at m)

theorem numeral_injective (g : a.Valid) : Function.Injective (numeral a) := by
  intro m n e
  apply Board.stage_injective g
  rw [← index_at h,← index_at h,e]

theorem minus_at (m n : ℕ) : minus (numeral a m) (numeral a n) = numeral a (m - n) :=
  h.equal (number n •ₜ prior •ₜ number m) (number (m - n)) (by intro D _; exact sub_at m n)

theorem higher_at (m n : ℕ) : higher (numeral a m) (numeral a n) = numeral a (max m n) :=
  h.equal (number n •ₜ prior •ₜ number m •ₜ next •ₜ number n) (number (max m n))
    (by intro D _; exact max_at m n)

theorem combine_at (m : ℕ) : combine (numeral a m) = code a (Merge.same m) :=
  h.equal (first •ₜ (number m •ₜ advance •ₜ adjacent)) (Merge.same m) (by intro D _; exact same_at m)

theorem pad_eq (m k : ℕ) : pad (numeral a m) (numeral a k) = code a (Merge.pad k m) :=
  h.equal (second •ₜ (number k •ₜ raise •ₜ
    (Term.pair •ₜ (number m •ₜ Term.b •ₜ Merge.promoteBase) •ₜ Term.identity))) (Merge.pad k m)
      (by intro D _; exact pad_at m k)

theorem conjunction_at (m n : ℕ) :
    conjunction (numeral a m) (numeral a n) = code a (Merge.merge m n) := by
  rw [conjunction,higher_at h,combine_at h,minus_at h,minus_at h,pad_eq h,pad_eq h,
    show n - m = max m n - m by omega,show m - n = max m n - n by omega]
  rfl

end Hstar.Observation.Completion.Reflection.RankFold
