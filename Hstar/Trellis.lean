module

public import Hstar.ApplicationDegree
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Finite tables on adjacent pairs

Each generator emits a word at every cell of a shrinking triangle.
Composition is unrestricted. Cost counts cells and output bits, with
each intermediate word produced once.
-/

@[expose] public section

namespace Hstar.Trellis

open ApplicationDegree

abbrev Word := List Bool

variable {A B : Type}

/-- The right boundary adds one cell even to an empty input. -/
structure Table (A : Type) where
  letter : Bool → A
  stop : A
  mul : A → A → A
  emit : A → Word

def pairs (f : A → A → B) (xs : List A) : List B := xs.zipWith f xs.tail

@[simp] theorem pairs_length (f : A → A → B) (xs : List A) :
    (pairs f xs).length = xs.length - 1 := by
  simp [pairs]

theorem pairs_cons (f : A → A → B) (a b : A) (xs : List A) :
    pairs f (a :: b :: xs) = f a b :: pairs f (b :: xs) := rfl

/-- Emit a row from left to right and continue with its adjacent pairs. -/
def rows (mul : A → A → A) (emit : A → Word) : List A → Word
  | [] => []
  | a :: xs => (a :: xs).flatMap emit ++ rows mul emit (pairs mul (a :: xs))
termination_by xs => xs.length
decreasing_by simp

theorem rows_of_ne_nil (mul : A → A → A) (emit : A → Word) (ys : List A) (h : ys ≠ []) :
    rows mul emit ys = ys.flatMap emit ++ rows mul emit (pairs mul ys) := by
  cases ys with
  | nil => contradiction
  | cons => rw [rows]

def Table.run (t : Table A) (xs : Word) : Word :=
  rows t.mul t.emit (xs.map t.letter ++ [t.stop])

/-- Number of cells, including the first row. -/
def cells : Nat → Nat
  | 0 => 0
  | n + 1 => n + 1 + cells n

theorem twice_cells (n : Nat) : 2 * cells n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cells]; nlinarith

theorem rows_length (mul : A → A → A) (emit : A → Word) (m : Nat)
    (h : ∀ a, (emit a).length ≤ m) (xs : List A) :
    (rows mul emit xs).length ≤ m * cells xs.length := by
  have row (ys : List A) : (ys.flatMap emit).length ≤ m * ys.length := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      have := h a
      omega
  cases xs with
  | nil => simp [rows, cells]
  | cons a xs =>
    rw [rows, List.length_append, List.length_cons, cells, Nat.mul_add]
    apply Nat.add_le_add (row (a :: xs))
    simpa only [pairs_length, List.length_cons, Nat.add_sub_cancel] using
      rows_length mul emit m h (pairs mul (a :: xs))
termination_by xs.length
decreasing_by simp

def Table.stage (t : Table A) : Stage :=
  ⟨t.run, fun xs => cells (xs.length + 1) + (t.run xs).length⟩

theorem Table.bound [Finite A] (t : Table A) : t.stage.Bound 2 := by
  obtain ⟨m, hm⟩ := (Set.finite_range fun a => (t.emit a).length).bddAbove
  refine ⟨2 * m + 2, fun xs => ?_⟩
  have h : (t.run xs).length ≤ m * cells (xs.length + 1) := by
    simpa only [run, List.length_append, List.length_map, List.length_singleton] using
      rows_length t.mul t.emit m (fun a => hm ⟨a, rfl⟩) (xs.map t.letter ++ [t.stop])
  have hc : cells (xs.length + 1) ≤ (xs.length + 1) ^ 2 := by
    nlinarith [twice_cells (xs.length + 1)]
  change cells (xs.length + 1) + (t.run xs).length + ((t.run xs).length + 1) ≤ _
  rw [Nat.add_mul, Nat.mul_assoc]
  have := h.trans (Nat.mul_le_mul_left m hc)
  have hp : 0 < (xs.length + 1) ^ 2 := Nat.pow_pos (by omega)
  omega

/-- All nonempty composition trees of finite tables. -/
inductive Uses : Nat → Stage → Prop
  | table {A : Type} [Finite A] (t : Table A) : Uses 1 t.stage
  | comp {i j f g} : Uses i f → Uses j g → Uses (i + j) (f.comp g)

theorem Uses.bound {n : Nat} {s : Stage} (hs : Uses n s) : s.Bound (2 ^ n) := by
  induction hs with
  | table t => exact t.bound
  | comp _ _ hf hg =>
    rw [pow_add, Nat.mul_comm]
    exact hf.comp hg (Nat.pow_pos (by decide))

def Built (s : Stage) : Prop := ∃ n, Uses n s

theorem Built.polynomial {s : Stage} (hs : Built s) : ∃ k, 1 ≤ k ∧ s.Bound k := by
  obtain ⟨n, h⟩ := hs
  exact ⟨_, Nat.pow_pos (by decide : 0 < 2), h.bound⟩

def Generates (f : Word → Word) : Prop := ∃ s, Built s ∧ s.run = f

theorem generates_table [Finite A] (t : Table A) : Generates t.run :=
  ⟨_, ⟨_, .table t⟩, rfl⟩

theorem Generates.comp {f g : Word → Word} (hf : Generates f) (hg : Generates g) :
    Generates (f ∘ g) := by
  obtain ⟨s, ⟨_, hs⟩, rfl⟩ := hf
  obtain ⟨t, ⟨_, ht⟩, rfl⟩ := hg
  exact ⟨_, ⟨_, hs.comp ht⟩, rfl⟩

end Hstar.Trellis
