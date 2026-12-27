module

public import Hstar.Trellis
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Polynomial padding by composition of finite tables

A table can copy a word and append quadratically many zeros. The right
edge of a second triangle gives reversal, hence padding on either side.
-/

@[expose] public section

namespace Hstar.Trellis

private def rev : Table (Bool ⊕ Option Bool) where
  letter := Sum.inl
  stop := .inr none
  mul x y := match x, y with
    | .inl b, .inr _ => .inr (some b)
    | _, _ => x
  emit x := Sum.elim (fun _ => []) Option.toList x

private theorem rev_step (xs : Word) (x : Bool) (b : Option Bool) :
    pairs rev.mul (xs.map rev.letter ++ [rev.letter x, .inr b]) =
      xs.map rev.letter ++ [.inr (some x)] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.cons_append]
    rw [← List.cons_append, ← ih]
    cases xs <;> rfl

private theorem rev_rows (xs : Word) (b : Option Bool) :
    rows rev.mul rev.emit (xs.map rev.letter ++ [.inr b]) = b.toList ++ xs.reverse := by
  induction xs using List.reverseRecOn generalizing b with
  | nil => rw [List.map_nil, List.nil_append, rows]; simp [pairs, rows, rev]
  | append_singleton xs x ih =>
    rw [List.map_append, List.append_assoc, List.map_singleton, List.singleton_append]
    rw [rows_of_ne_nil _ _ _ (by simp), rev_step, ih, List.flatMap_append]
    have e : (xs.map rev.letter).flatMap rev.emit = [] := by
      clear ih
      induction xs with
      | nil => rfl
      | cons a xs u =>
        rw [List.map_cons, List.flatMap_cons, u]
        rfl
    rw [e, List.nil_append, List.reverse_append, List.reverse_singleton]
    simp [rev]

theorem generates_reverse : Generates List.reverse := by
  have h : rev.run = List.reverse := by
    funext xs
    exact rev_rows xs none
  exact h ▸ generates_table rev

/-- Every non-letter emits two zeros. -/
def grow : Table (Option Bool) where
  letter := some
  stop := none
  mul _ _ := none
  emit a := match a with
    | some b => [b]
    | none => [false, false]

private theorem grow_zeros (n : Nat) :
    rows grow.mul grow.emit (List.replicate n none) = List.replicate (2 * cells n) false := by
  induction n with
  | zero => simp [rows, cells]
  | succ n ih =>
    have hp (xs : List (Option Bool)) (a : Option Bool) :
        pairs grow.mul (a :: xs) = List.replicate xs.length none := by
      induction xs generalizing a with
      | nil => rfl
      | cons b xs ih => rw [pairs_cons, ih, List.length_cons, List.replicate_succ]; rfl
    have he (k : Nat) : (List.replicate k none).flatMap grow.emit = List.replicate (2 * k) false := by
      induction k with
      | zero => rfl
      | succ k u =>
        rw [List.replicate_succ, List.flatMap_cons, u, Nat.mul_succ, Nat.add_comm, List.replicate_add]
        rfl
    rw [List.replicate_succ, rows, hp, List.length_replicate, ih,
      ← List.replicate_succ, he, cells, ← List.replicate_add, Nat.mul_add 2 (n + 1)]

theorem grow_run (xs : Word) :
    grow.run xs = xs ++ List.replicate (2 + xs.length * (xs.length + 1)) false := by
  have hp (ys : Word) : pairs grow.mul (ys.map grow.letter ++ [grow.stop]) =
      List.replicate ys.length none := by
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      rw [List.length_cons, List.replicate_succ, ← ih, List.map_cons, List.cons_append]
      cases ys <;> rfl
  have he : (xs.map grow.letter).flatMap grow.emit = xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.map_cons, List.flatMap_cons, ih]; rfl
  rw [Table.run, rows_of_ne_nil _ _ _ (by simp), hp, grow_zeros, twice_cells, List.flatMap_append, he,
    List.append_assoc, List.replicate_add]
  rfl

private def Pads (p : Nat → Nat) : Prop :=
  ∃ f, Generates f ∧ ∀ xs : Word, ∃ n, p xs.length ≤ n ∧ f xs = xs ++ List.replicate n false

private theorem Pads.more {p q : Nat → Nat} (h : Pads p)
    (step : ∀ l n, p l ≤ n → q l ≤ n + (2 + (l + n) * (l + n + 1))) : Pads q := by
  obtain ⟨f, hf, hp⟩ := h
  refine ⟨_, (generates_table grow).comp hf, fun xs => ?_⟩
  obtain ⟨n, hn, he⟩ := hp xs
  refine ⟨_, step _ _ hn, ?_⟩
  rw [Function.comp_apply, grow_run, he, List.length_append, List.length_replicate,
    List.append_assoc, ← List.replicate_add]

private theorem pads_power (k : Nat) : Pads (fun n => (n + 1) ^ k) := by
  induction k with
  | zero => exact ⟨_, generates_table grow, fun xs => ⟨_, by simp only [pow_zero]; omega, grow_run xs⟩⟩
  | succ k ih =>
    apply ih.more
    intro l n h
    rw [pow_succ]
    exact (Nat.mul_le_mul_right (l + 1) h).trans (by nlinarith)

private theorem pads_polynomial (c k : Nat) : Pads (fun n => c * (n + 1) ^ k) := by
  induction c with
  | zero =>
    apply (pads_power k).more
    intro l n _
    rw [zero_mul]
    exact Nat.zero_le _
  | succ c ih =>
    cases c with
    | zero => simpa using pads_power k
    | succ c =>
      apply ih.more
      intro l n h
      rw [Nat.succ_mul]
      have h' : (l + 1) ^ k ≤ n := (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)).trans h
      nlinarith

/-- One composition works for every input, including the empty word. -/
theorem padding (c k : Nat) :
    ∃ f, Generates f ∧ ∀ xs : Word, ∃ l r,
      c * (xs.length + 1) ^ k ≤ l ∧ c * (xs.length + 1) ^ k ≤ r ∧
      f xs = List.replicate l false ++ xs ++ List.replicate r false := by
  obtain ⟨g, hg, h⟩ := pads_polynomial c k
  refine ⟨_, generates_reverse.comp (hg.comp (generates_reverse.comp hg)), fun xs => ?_⟩
  obtain ⟨r, hr, er⟩ := h xs
  obtain ⟨l, hl, el⟩ := h (g xs).reverse
  rw [List.length_reverse, er, List.length_append, List.length_replicate] at hl
  refine ⟨l, r, (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)).trans hl, hr, ?_⟩
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, el, List.reverse_append,
    List.reverse_reverse, List.reverse_replicate, er, List.append_assoc]

end Hstar.Trellis
