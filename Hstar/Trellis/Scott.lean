module

public import Hstar.Trellis

/-!
# Realizing a trellis with Scott lists

A single traversal constructs the next row without recomputing its
suffixes. All equations hold in the observation model, independently
of the choice of machine for charging the cell cost.
-/

@[expose] public noncomputable section

namespace Hstar.Trellis.Scott

open Observation (Behavior)
open Observation.Behavior ClosedLambda TestingLogic.Testable

local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "F" => falseSelector
local notation "R" => (Algebra.denote Term.inr : Behavior)
local notation "P" => (Algebra.denote Term.pair : Behavior)
local notation "Y" => (Algebra.denote Term.leastFixedPoint : Behavior)
local notation "bits" => encodeList bool
local infixl:70 " ⬝ " => Behavior.app

variable {A : Type}

def list (e : A → Behavior) : List A → Behavior
  | [] => K
  | a :: xs => inr (Algebra.pair (e a) (list e xs))

def unfoldList : Behavior := lam4 (v0 ⋆ v3 ⋆ (v2 ⋆ v1))

def loop (z c : Behavior) : Behavior := fixed (unfoldList ⬝ z ⬝ c)

theorem loop_eq (z c x : Behavior) : loop z c ⬝ x = x ⬝ z ⬝ (c ⬝ loop z c) := by
  have h : loop z c = unfoldList ⬝ z ⬝ c ⬝ loop z c := fixed_unfold _
  conv => lhs; lhs; rw [h]
  unfold unfoldList
  beta

theorem loop_nil (z c : Behavior) : loop z c ⬝ K = z := by rw [loop_eq, k_apply]

theorem loop_cell (z c p : Behavior) :
    loop z c ⬝ inr p = c ⬝ loop z c ⬝ p := by rw [loop_eq, inr_apply]

def copyCell : Behavior := lam2 (cst R ⋆ (cst P ⋆ (v0 ⋆ cst K) ⋆ (v1 ⋆ (v0 ⋆ cst F))))

theorem copyCell_eq (r x y : Behavior) :
    copyCell ⬝ r ⬝ Algebra.pair x y = inr (Algebra.pair x (r ⬝ y)) := by
  have h (p : Behavior) : copyCell ⬝ r ⬝ p = inr (Algebra.pair (p ⬝ K) (r ⬝ (p ⬝ F))) := by
    unfold copyCell
    beta
  rw [h, Observation.Behavior.pair_apply, Observation.Behavior.pair_apply, k_apply,
    falseSelector_apply]

def append : Behavior := lam2 (cst Y ⋆ (cst unfoldList ⋆ v0 ⋆ cst copyCell) ⋆ v1)

theorem append_bits (xs ys : Word) : append ⬝ bits xs ⬝ bits ys = bits (xs ++ ys) := by
  have h (x y : Behavior) : append ⬝ x ⬝ y = Y ⬝ (unfoldList ⬝ y ⬝ copyCell) ⬝ x := by
    unfold append
    beta
  rw [h, leastFixedPoint_apply]
  change loop (bits ys) copyCell ⬝ bits xs = _
  induction xs with
  | nil => rw [encodeList, loop_nil, List.nil_append]
  | cons a xs ih =>
    rw [encodeList, loop_cell, copyCell_eq, ih, List.cons_append, encodeList]

def emitCell (out : Behavior) : Behavior :=
  lam2 (cst append ⋆ (cst out ⋆ (v0 ⋆ cst K)) ⋆ (v1 ⋆ (v0 ⋆ cst F)))

theorem emitCell_eq (o r x y : Behavior) :
    emitCell o ⬝ r ⬝ Algebra.pair x y = append ⬝ (o ⬝ x) ⬝ (r ⬝ y) := by
  have h (p : Behavior) :
      emitCell o ⬝ r ⬝ p = append ⬝ (o ⬝ (p ⬝ K)) ⬝ (r ⬝ (p ⬝ F)) := by
    unfold emitCell
    beta
  rw [h, Observation.Behavior.pair_apply, Observation.Behavior.pair_apply, k_apply,
    falseSelector_apply]

theorem emit_eq {o : Behavior} {e : A → Behavior} {out : A → Word}
    (h : ∀ a, o ⬝ e a = bits (out a)) (xs : List A) :
    loop K (emitCell o) ⬝ list e xs = bits (xs.flatMap out) := by
  induction xs with
  | nil => rw [list, loop_nil]; rfl
  | cons a xs ih =>
    rw [list, loop_cell, emitCell_eq, h, ih, append_bits, List.flatMap_cons]

def combine (m : Behavior) : Behavior :=
  lam3 (cst R ⋆ (cst P ⋆ (cst m ⋆ v2 ⋆ (v0 ⋆ cst K)) ⋆ v1))

theorem combine_eq (m a t b s : Behavior) :
    combine m ⬝ a ⬝ t ⬝ Algebra.pair b s = inr (Algebra.pair (m ⬝ a ⬝ b) t) := by
  have h (p : Behavior) :
      combine m ⬝ a ⬝ t ⬝ p = inr (Algebra.pair (m ⬝ a ⬝ (p ⬝ K)) t) := by
    unfold combine
    beta
  rw [h, Observation.Behavior.pair_apply, k_apply]

def nextCell (m : Behavior) : Behavior :=
  lam2 (v0 ⋆ cst F ⋆ cst K ⋆ (cst (combine m) ⋆ (v0 ⋆ cst K) ⋆ (v1 ⋆ (v0 ⋆ cst F))))

theorem nextCell_eq (m r a t : Behavior) :
    nextCell m ⬝ r ⬝ Algebra.pair a t = t ⬝ K ⬝ (combine m ⬝ a ⬝ (r ⬝ t)) := by
  have h (p : Behavior) : nextCell m ⬝ r ⬝ p =
      p ⬝ F ⬝ K ⬝ (combine m ⬝ (p ⬝ K) ⬝ (r ⬝ (p ⬝ F))) := by
    unfold nextCell
    beta
  rw [h, Observation.Behavior.pair_apply, Observation.Behavior.pair_apply, k_apply,
    falseSelector_apply]

theorem next_eq {m : Behavior} {e : A → Behavior} {mul : A → A → A}
    (h : ∀ a b, m ⬝ e a ⬝ e b = e (mul a b)) (xs : List A) :
    loop K (nextCell m) ⬝ list e xs = list e (pairs mul xs) := by
  induction xs with
  | nil => rw [list, loop_nil]; rfl
  | cons a xs ih =>
    rw [list, loop_cell, nextCell_eq, ih]
    cases xs with
    | nil => rw [list, k_apply]; rfl
    | cons b xs => rw [list, inr_apply, combine_eq, h, pairs_cons, list]

def readCell (letter : Behavior) : Behavior :=
  lam2 (cst R ⋆ (cst P ⋆ (cst letter ⋆ (v0 ⋆ cst K)) ⋆ (v1 ⋆ (v0 ⋆ cst F))))

theorem readCell_eq (l r x y : Behavior) :
    readCell l ⬝ r ⬝ Algebra.pair x y = inr (Algebra.pair (l ⬝ x) (r ⬝ y)) := by
  have h (p : Behavior) : readCell l ⬝ r ⬝ p =
      inr (Algebra.pair (l ⬝ (p ⬝ K)) (r ⬝ (p ⬝ F))) := by
    unfold readCell
    beta
  rw [h, Observation.Behavior.pair_apply, Observation.Behavior.pair_apply, k_apply,
    falseSelector_apply]

theorem read_eq {l : Behavior} {e : A → Behavior} {letter : Bool → A}
    (h : ∀ b, l ⬝ bool.encode b = e (letter b)) (stop : A) (xs : Word) :
    loop (list e [stop]) (readCell l) ⬝ bits xs = list e (xs.map letter ++ [stop]) := by
  induction xs with
  | nil => rw [encodeList, loop_nil]; rfl
  | cons b xs ih =>
    rw [encodeList, loop_cell, readCell_eq, h, ih, List.map_cons, List.cons_append, list]

def rowCell (m o : Behavior) : Behavior :=
  lam2 (cst append ⋆ (cst (loop K (emitCell o)) ⋆ (cst R ⋆ v0)) ⋆
    (v1 ⋆ (cst (loop K (nextCell m)) ⋆ (cst R ⋆ v0))))

theorem rowCell_eq (m o r p : Behavior) :
    rowCell m o ⬝ r ⬝ p = append ⬝ (loop K (emitCell o) ⬝ inr p) ⬝
      (r ⬝ (loop K (nextCell m) ⬝ inr p)) := by
  unfold rowCell
  beta

theorem rows_eq {m o : Behavior} {e : A → Behavior} {mul : A → A → A} {out : A → Word}
    (hm : ∀ a b, m ⬝ e a ⬝ e b = e (mul a b)) (ho : ∀ a, o ⬝ e a = bits (out a))
    (xs : List A) : loop K (rowCell m o) ⬝ list e xs = bits (rows mul out xs) := by
  cases xs with
  | nil => rw [list, loop_nil, rows]; rfl
  | cons a xs =>
    rw [list, loop_cell, rowCell_eq, ← list.eq_2 e a xs, emit_eq ho, next_eq hm,
      rows_eq hm ho (pairs mul (a :: xs)), append_bits, rows]
termination_by xs.length
decreasing_by simp

/-- The finite tables are the only parameters of the traversal. -/
theorem realizes (t : Table A) (e : A → Behavior) (m o : Behavior)
    (hm : ∀ a b, m ⬝ e a ⬝ e b = e (t.mul a b))
    (ho : ∀ a, o ⬝ e a = bits (t.emit a)) :
    ∃ f : Behavior, t.stage.Realizes f := by
  let l := lam1 (v0 ⋆ cst (e (t.letter true)) ⋆ cst (e (t.letter false)))
  have hl (b : Bool) : l ⬝ bool.encode b = e (t.letter b) := by
    have h (x : Behavior) : l ⬝ x = x ⬝ e (t.letter true) ⬝ e (t.letter false) := by
      unfold l
      beta
    rw [h]
    cases b
    · exact falseSelector_apply _ _
    · exact k_apply _ _
  refine ⟨Algebra.comp (loop K (rowCell m o)) (loop (list e [t.stop]) (readCell l)), ?_⟩
  intro xs
  rw [Observation.Behavior.comp_apply, read_eq hl, rows_eq hm ho]
  rfl

end Hstar.Trellis.Scott
