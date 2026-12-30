module

public import Hstar.Oracle.BoardPads

/-! # Four clauses computing the entire rank alignment table

Each entry stores both promotions to the higher rank, its successor
operation, and the conjunctions at that rank and its successor.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board
open Reflection.Finite Sequent
variable {a : Alphabet}
local notation "U" => Program a
local notation "O" => origin a

def row (p q r b s t : U) := tuple p (tuple q (tuple r (tuple b (tuple s t))))

theorem row_eq (p q r b s t p' q' r' b' s' t' : U) :
    row p q r b s t = row p' q' r' b' s' t' ↔
      p = p' ∧ q = q' ∧ r = r' ∧ b = b' ∧ s = s' ∧ t = t' := by
  simp only [row,tuple_eq]

inductive Align : U → U → Prop where
  | start : Align (tuple O O)
      (row O O O (code a Merge.promoteBase) (code a Merge.zero) (code a Merge.one))
  | both {r b s t} : Align (tuple r r) (row O O r b s t) →
      Align (tuple (mark r) (mark r)) (row O O (mark r) (ascend b) t (lift (lift s)))
  | first {x r q b s t} : Align (tuple r x) (row O q r b s t) →
      Align (tuple (mark r) x) (row O (dot b q) (mark r) (ascend b) t (lift (lift s)))
  | second {x r p b s t} : Align (tuple x r) (row p O r b s t) →
      Align (tuple x (mark r)) (row (dot b p) O (mark r) (ascend b) t (lift (lift s)))

def recordAt (a : Alphabet) (m n : ℕ) :=
  let r := max m n
  row (code a (Merge.pad (r-m) m)) (code a (Merge.pad (r-n) n)) (stage a r)
    (code a (Merge.promoteOne r)) (code a (Merge.same r)) (code a (Merge.same (r+1)))

theorem record_left (a : Alphabet) (m k : ℕ) :
    recordAt a m (m+k) = row (code a (Merge.pad k m)) (origin a) (stage a (m+k))
      (code a (Merge.promoteOne (m+k))) (code a (Merge.same (m+k)))
      (code a (Merge.same (m+k+1))) := by
  rw [recordAt,max_eq_right (Nat.le_add_right m k),Nat.add_sub_cancel_left,Nat.sub_self]
  rfl

theorem record_right (a : Alphabet) (m k : ℕ) :
    recordAt a (m+k) m = row (origin a) (code a (Merge.pad k m)) (stage a (m+k))
      (code a (Merge.promoteOne (m+k))) (code a (Merge.same (m+k)))
      (code a (Merge.same (m+k+1))) := by
  rw [recordAt,max_eq_left (Nat.le_add_right m k),Nat.add_sub_cancel_left,Nat.sub_self]
  rfl

theorem record_diag (a : Alphabet) (m : ℕ) :
    recordAt a m m = row (origin a) (origin a) (stage a m)
      (code a (Merge.promoteOne m)) (code a (Merge.same m)) (code a (Merge.same (m+1))) :=
  record_left a m 0

theorem diagonal (a : Alphabet) (m : ℕ) :
    Align (tuple (stage a m) (stage a m)) (recordAt a m m) := by
  induction m with
  | zero => rw [record_diag a 0]; exact .start
  | succ m ih =>
    rw [record_diag a m] at ih
    rw [record_diag a (m+1)]
    exact @Align.both a (stage a m) (code a (Merge.promoteOne m))
      (code a (Merge.same m)) (code a (Merge.same (m+1))) ih

theorem align (a : Alphabet) (m n : ℕ) :
    Align (tuple (stage a m) (stage a n)) (recordAt a m n) := by
  rcases le_total m n with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction k with
    | zero => exact diagonal a m
    | succ k ih =>
      rw [record_left] at ih ⊢
      exact @Align.second a (stage a m) (stage a (m+k)) (code a (Merge.pad k m))
        (code a (Merge.promoteOne (m+k))) (code a (Merge.same (m+k)))
        (code a (Merge.same (m+k+1))) ih
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact diagonal a n
  | succ k ih =>
    rw [record_right] at ih ⊢
    exact @Align.first a (stage a n) (stage a (n+k)) (code a (Merge.pad k n))
      (code a (Merge.promoteOne (n+k))) (code a (Merge.same (n+k)))
      (code a (Merge.same (n+k+1))) ih

theorem Align.read (h : a.Valid) {x y : U} (d : Align x y) :
    ∃ m n, x = tuple (stage a m) (stage a n) ∧ y = recordAt a m n := by
  induction d with
  | start => exact ⟨0,0,rfl,(record_left a 0 0).symm⟩
  | both _ ih =>
    obtain ⟨m,n,e,c⟩ := ih
    obtain ⟨rfl,g⟩ := (tuple_eq _ _ _ _).mp e
    obtain rfl := stage_injective h g
    rw [record_diag a m] at c
    obtain ⟨_,_,_,rfl,rfl,rfl⟩ := (row_eq ..).mp c
    exact ⟨m+1,m+1,rfl,(record_left a (m+1) 0).symm⟩
  | first _ ih =>
    obtain ⟨m,n,e,c⟩ := ih
    obtain ⟨rfl,rfl⟩ := (tuple_eq _ _ _ _).mp e
    have hi : m = max m n := stage_injective h ((row_eq ..).mp c).2.2.1
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ m by omega)
    rw [record_right] at c
    obtain ⟨_,rfl,_,rfl,rfl,rfl⟩ := (row_eq ..).mp c
    exact ⟨n+(k+1),n,rfl,(record_right a n (k+1)).symm⟩
  | second _ ih =>
    obtain ⟨m,n,e,c⟩ := ih
    obtain ⟨rfl,rfl⟩ := (tuple_eq _ _ _ _).mp e
    have hi : n = max m n := stage_injective h ((row_eq ..).mp c).2.2.1
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
    rw [record_left] at c
    obtain ⟨rfl,_,_,rfl,rfl,rfl⟩ := (row_eq ..).mp c
    exact ⟨m,m+(k+1),rfl,(record_left a m (k+1)).symm⟩

end Hstar.Observation.Completion.Reflection.Board
