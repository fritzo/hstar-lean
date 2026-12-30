module

public import Hstar.Oracle.BoardPads

/-! # Compiling rank alignment to two more binary Horn rules
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Board
open Reflection.Finite Sequent
open Shallow.Basis (concrete)
open DataTerms (value curry)
open Formal (first second pointwise)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

variable {a : Alphabet}
local notation "U" => Program a


def arrange (x y f : U) :=
  ap (code a curry) (sub (dot f (dot x (code a first))) (dot y (code a second)))

/-- The input pair gives two ranks. The output pair gives a common
rank and the binary program for conjunction. -/
inductive Blend : U → U → Prop where
  | left {m n g f} : Pad (tuple m n) g → Same n f →
      Blend (tuple m n) (tuple n (arrange g (origin a) f))
  | right {m n g f} : Pad (tuple n m) g → Same m f →
      Blend (tuple m n) (tuple m (arrange (origin a) g f))

def result (a : Alphabet) (m n : ℕ) :=
  tuple (stage a (max m n)) (code a (Merge.merge m n))

theorem left (a : Alphabet) (m k : ℕ) : result a m (m+k) =
    tuple (stage a (m+k))
      (arrange (code a (Merge.pad k m)) (origin a) (code a (Merge.same (m+k)))) := by
  rw [result,Merge.merge,max_eq_right (Nat.le_add_right m k),Nat.add_sub_cancel_left,Nat.sub_self]
  rfl

theorem right (a : Alphabet) (n k : ℕ) : result a (n+k) n =
    tuple (stage a (n+k))
      (arrange (origin a) (code a (Merge.pad k n)) (code a (Merge.same (n+k)))) := by
  rw [result,Merge.merge,max_eq_left (Nat.le_add_right n k),Nat.add_sub_cancel_left,Nat.sub_self]
  rfl

theorem blend (a : Alphabet) (m n : ℕ) :
    Blend (tuple (stage a m) (stage a n)) (result a m n) := by
  rcases le_total m n with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [left]
    exact .left (pad a m k) (same _ _)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [right]
  exact .right (pad a n k) (same _ _)

theorem Blend.read (h : a.Valid) {x y : U} (d : Blend x y) :
    ∃ m n, x = tuple (stage a m) (stage a n) ∧ y = result a m n := by
  cases d with
  | left p s =>
    obtain ⟨m,k,e,rfl⟩ := p.read h
    obtain ⟨rfl,rfl⟩ := (tuple_eq _ _ _ _).mp e
    obtain ⟨n,t,rfl⟩ := s.read
    obtain rfl := stage_injective h t
    exact ⟨m,m+k,rfl,(Board.left _ _ _).symm⟩
  | right p s =>
    obtain ⟨n,k,e,rfl⟩ := p.read h
    obtain ⟨rfl,rfl⟩ := (tuple_eq _ _ _ _).mp e
    obtain ⟨m,t,rfl⟩ := s.read
    obtain rfl := stage_injective h t
    exact ⟨n+k,n,rfl,(Board.right _ _ _).symm⟩

theorem blend_iff (h : a.Valid) (m n : ℕ) (y : U) :
    Blend (tuple (stage a m) (stage a n)) y ↔ y = result a m n := by
  refine ⟨fun d => ?_,fun e => e.symm ▸ blend a m n⟩
  obtain ⟨i,j,e,b⟩ := d.read h
  obtain ⟨u,v⟩ := (tuple_eq _ _ _ _).mp e
  rwa [stage_injective h u,stage_injective h v]

end Hstar.Observation.Completion.Reflection.Board
