module

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
public import Hstar.Trellis
import Hstar.Trellis.Padding

/-!
# Compiling local evolution into finite tables

Two adjacent-pair passes implement one three-cell update. A fixed
composition therefore suffices whenever a local rule computes the
answer with polynomial blank margins.
-/

@[expose] public section

namespace Hstar.Trellis

variable {A B : Type}

private theorem pairs_map (f : A → B) (g : B → B → B) (xs : List A) :
    pairs g (xs.map f) = pairs (fun a b => g (f a) (f b)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs => exact congrArg (List.cons (g (f a) (f b))) ih

private theorem map_pairs {C : Type} (f : B → C) (g : A → A → B) (xs : List A) :
    (pairs g xs).map f = pairs (fun a b => f (g a b)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs => exact congrArg (List.cons (f (g a b))) ih

private theorem emit_row (mul : A → A → A) (emit : A → Word) (xs : List A) :
    rows mul emit xs = xs.flatMap emit ++ rows mul emit (pairs mul xs) := by
  cases xs with
  | nil => rfl
  | cons => rw [rows]

/-- Encode letters and append a fixed suffix, with all later rows silent. -/
def frame (code : Bool → Word) (suffix : Word) : Table (Bool ⊕ Bool) where
  letter := Sum.inl
  stop := .inr true
  mul _ _ := .inr false
  emit := Sum.elim code (fun b => if b then suffix else [])

theorem frame_run (code : Bool → Word) (suffix xs : Word) :
    (frame code suffix).run xs = xs.flatMap code ++ suffix := by
  let t := frame code suffix
  have silent (ys : List (Bool ⊕ Bool)) :
      rows t.mul t.emit (pairs t.mul ys) = [] := by
    have hp (zs : List (Bool ⊕ Bool)) : pairs t.mul zs = List.replicate (zs.length - 1) (.inr false) := by
      induction zs with
      | nil => rfl
      | cons a zs ih =>
        cases zs with
        | nil => rfl
        | cons b zs =>
          rw [pairs_cons, ih, List.length_cons, List.length_cons, Nat.add_sub_cancel,
            Nat.add_sub_cancel, List.length_cons, List.replicate_succ]
          rfl
    rw [hp]
    generalize ys.length - 1 = n
    induction n with
    | zero => simp [rows]
    | succ n ih =>
      rw [List.replicate_succ, rows, hp, List.length_cons, List.length_replicate,
        Nat.add_sub_cancel, ih]
      clear ih
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ, List.flatMap_cons, List.flatMap_cons]
        exact ih
  change t.run xs = _
  rw [Table.run, emit_row, silent, List.append_nil, List.flatMap_append, List.flatMap_map]
  simp [t, frame]

/-- A local update keeps the middle cell of each overlapping triple. -/
structure Local (A : Type) where
  letter : Bool → A
  update : A → A → A → A
  emit : A → Word

namespace Local

variable (m : Local A)

def step (xs : List A) : List A :=
  pairs (fun p q => m.update p.1 p.2 q.2) (pairs Prod.mk xs)

theorem step_cons (a b c : A) (xs : List A) :
    m.step (a :: b :: c :: xs) = m.update a b c :: m.step (b :: c :: xs) := rfl

@[simp] theorem step_length (xs : List A) : (m.step xs).length = xs.length - 2 := by
  simp only [step, pairs_length, Nat.sub_sub]

def trace : List A → Word
  | [] => []
  | a :: xs => (a :: xs).flatMap m.emit ++ trace (m.step (a :: xs))
termination_by xs => xs.length
decreasing_by rw [step_length, List.length_cons]; omega

/-- Ordinary rows alternate with silent rows of pairs. -/
def table : Table (A ⊕ (A × A)) where
  letter b := .inl (m.letter b)
  stop := .inl (m.letter false)
  mul x y := match x, y with
    | .inl a, .inl b => .inr (a, b)
    | .inr p, .inr q => .inl (m.update p.1 p.2 q.2)
    | _, _ => x
  emit := Sum.elim m.emit (fun _ => [])

theorem rows_eq (xs : List A) :
    rows m.table.mul m.table.emit (xs.map Sum.inl) = m.trace xs := by
  cases xs with
  | nil => simp [rows, trace]
  | cons a xs =>
    have left (ys : List A) : pairs m.table.mul (ys.map Sum.inl) =
        (pairs Prod.mk ys).map Sum.inr := by rw [pairs_map, map_pairs]; rfl
    have right (ys : List A) : pairs m.table.mul ((pairs Prod.mk ys).map Sum.inr) =
        (m.step ys).map Sum.inl := by rw [pairs_map, step, map_pairs]; rfl
    rw [trace, emit_row, left, emit_row, right, rows_eq (m.step (a :: xs)),
      List.flatMap_map, List.flatMap_map]
    simp [table]
termination_by xs.length
decreasing_by rw [step_length, List.length_cons]; omega

theorem table_run (xs : Word) :
    m.table.run xs = m.trace ((xs ++ [false]).map m.letter) := by
  rw [← rows_eq, Table.run, List.map_map, List.map_append]
  rfl

end Local

/-- Enough zeros on both sides of a fixed framing suffice. The margin
depends on the input length and is chosen uniformly for all inputs. -/
def WithMargins (m : Local A) (code : Bool → Word) (suffix : Word) (c k : Nat)
    (f : Word → Word) : Prop :=
  ∀ (xs : Word) (l r : Nat), c * (xs.length + 1) ^ k ≤ l → c * (xs.length + 1) ^ k ≤ r →
    m.trace ((List.replicate l false ++ (xs.flatMap code ++ suffix) ++
      List.replicate r false).map m.letter) = f xs

theorem WithMargins.generates [Finite A] {m : Local A} {code : Bool → Word} {suffix : Word}
    {c k : Nat} {f : Word → Word} (h : WithMargins m code suffix c k f)
    (pos : ∀ b, 1 ≤ (code b).length) : Generates f := by
  let := Fintype.ofFinite A
  obtain ⟨p, hp, pad⟩ := padding c k
  have he : m.table.run ∘ p ∘ (frame code suffix).run = f := by
    funext xs
    have hlen : xs.length ≤ (xs.flatMap code ++ suffix).length := by
      induction xs with
      | nil => exact Nat.zero_le _
      | cons b xs ih =>
        rw [List.flatMap_cons, List.append_assoc, List.length_append, List.length_cons]
        have := pos b
        omega
    obtain ⟨l, r, hl, hr, eq⟩ := pad (xs.flatMap code ++ suffix)
    have hm := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) k)
    rw [Function.comp_apply, Function.comp_apply, frame_run, eq, Local.table_run,
      List.append_assoc _ (List.replicate r false), ← List.replicate_succ']
    exact h xs l (r + 1) (hm.trans hl) ((hm.trans hr).trans (Nat.le_succ r))
  exact he ▸ (generates_table m.table).comp (hp.comp (generates_table (frame code suffix)))

end Hstar.Trellis
