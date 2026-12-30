module

public import Hstar.Oracle.BoardLevels

/-! # Binary relations for the rank operations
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


def ascend (x : U) := ap (code a .b) x

inductive Rise : U → U → Prop where
  | zero : Rise (origin a) (code a Merge.promoteBase)
  | step {x f} : Rise x f → Rise (mark x) (ascend f)

theorem rise (a : Alphabet) (n : ℕ) : Rise (stage a n) (code a (Merge.promoteOne n)) := by
  induction n with
  | zero => exact .zero
  | succ _ i => exact .step i

theorem Rise.read {x f : U} (d : Rise x f) :
    ∃ n, x = stage a n ∧ f = code a (Merge.promoteOne n) := by
  induction d with
  | zero => exact ⟨0,rfl,rfl⟩
  | step _ i =>
    obtain ⟨n,rfl,rfl⟩ := i
    exact ⟨n+1,rfl,rfl⟩

/-- The key is a pair of input and output levels. -/
inductive Pad : U → U → Prop where
  | refl {x} : Level x → Pad (tuple x x) (origin a)
  | step {x y f g} : Pad (tuple x y) f → Rise y g → Pad (tuple x (mark y)) (dot g f)

theorem pad (a : Alphabet) (n k : ℕ) :
    Pad (tuple (stage a n) (stage a (n+k))) (code a (Merge.pad k n)) := by
  induction k with
  | zero => exact .refl (level a n)
  | succ k ih => exact .step ih (rise a (n+k))

theorem Pad.read (h : a.Valid) {x f : U} (d : Pad x f) :
    ∃ n k, x = tuple (stage a n) (stage a (n+k)) ∧ f = code a (Merge.pad k n) := by
  induction d with
  | refl e =>
    obtain ⟨n,rfl⟩ := e.read
    exact ⟨n,0,rfl,rfl⟩
  | step _ e i =>
    obtain ⟨n,k,u,rfl⟩ := i
    obtain ⟨rfl,rfl⟩ := (tuple_eq _ _ _ _).mp u
    obtain ⟨j,t,rfl⟩ := e.read
    have b := stage_injective h t
    subst j
    exact ⟨n,k+1,rfl,rfl⟩

def lift (f : U) :=
  let x := code a (pointwise (first ◆ first) (first ◆ second))
  let y := code a (pointwise (second ◆ first) (second ◆ second))
  ap (code a curry) (ap (code a curry) (sub (dot f x) y))

inductive Same : U → U → Prop where
  | zero : Same (origin a) (code a Merge.zero)
  | one : Same (mark (origin a)) (code a Merge.one)
  | step {x f} : Same x f → Same (mark (mark x)) (lift (lift f))

theorem same (a : Alphabet) : ∀ n, Same (stage a n) (code a (Merge.same n))
  | 0 => .zero
  | 1 => .one
  | n+2 => .step (same a n)

theorem Same.read {x f : U} (d : Same x f) :
    ∃ n, x = stage a n ∧ f = code a (Merge.same n) := by
  induction d with
  | zero => exact ⟨0,rfl,rfl⟩
  | one => exact ⟨1,rfl,rfl⟩
  | step _ i =>
    obtain ⟨n,rfl,rfl⟩ := i
    exact ⟨n+2,rfl,rfl⟩

end Hstar.Observation.Completion.Reflection.Board
