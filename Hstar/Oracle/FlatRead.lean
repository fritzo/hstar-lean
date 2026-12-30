module

public import Hstar.Oracle.FlatCompile
public import Hstar.Oracle.FlatClauses

/-! # Modular evaluation of the literal comprehension clause
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Raw
open LocalData (Syntax term tags)
open Reflection.Finite (Alphabet Program)
open UnaryHorn (Closed)
variable {a : Alphabet} {op : Term}
local notation "U" => Syntax a
local notation "B" => Sequent.basis (Syntax a)
local notation "hd" => Shallow.Basis.hd B
local notation "tl" => Shallow.Basis.tl B
local notation "comp" => Shallow.Basis.dot B
local notation "conj" => Shallow.Basis.push B
local notation "eqn" => Shallow.Basis.atom B
local notation "allQ" => Shallow.Basis.all B
local notation "F" => Flat.failure (Syntax a)
local notation "I" => Shallow.Basis.i B
variable {h : Unit → Program (tags a) → Prop}
open UnaryHorn (read)
open Seeded.Clauses (dot bin put)
variable (ρ : ℕ → Program (tags a))
local notation "E" => Expr ℕ

private theorem read_dot (x y : E) : read ρ (dot x y) = comp (read ρ x) (read ρ y) := rfl
private theorem read_put (x y : E) : read ρ (put x y) = conj (read ρ x) (read ρ y) := rfl
private theorem read_bin (x y z : E) :
    read ρ (bin x y z) = (B).bin (read ρ x) (read ρ y) (read ρ z) := rfl
private theorem read_deny (x : E) : read ρ (deny x) = allQ (read ρ x) := rfl
private theorem read_neg (x : E) : read ρ (neg x) = negative (read ρ x) := rfl
private theorem read_imp (x y : E) :
    read ρ (imp x y) = implies (read ρ x) (read ρ y) := rfl
private theorem read_atom (x y : E) :
    read ρ (atom x y) = eqn (read ρ x) (read ρ y) := rfl

theorem step_collect :
    (rule (Loop.stream a).observer op .collect).Step h ρ ↔
      h () (conj (ρ 0) (ρ 0)) →
      h () (conj (allQ (agrees (data a) (member a op) (ρ 0))) F) := by
  simp only [rule,collect,conclude,UnaryHorn.Clause.Step,read_put,read_deny,read_neg,read_imp,
    read_atom,read_bin,read_dot]
  rfl

end Raw

end Flat

end Hstar.Observation.Completion.Reflection
