module

public import Hstar.Oracle.DiagonalPrinciple
public import Hstar.Oracle.FlatClauses
public import Hstar.Oracle.LoopDirectBounds

/-! # A literal comprehension clause with a variable carrier
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Universal
open UnaryHorn (Clause)
open Raw (Label labels ok seq conclude atom deny imp)
open Seeded.Clauses (dot sub bin put mark)
open Formal (first second)
local notation "E" => Expr ℕ
local notation "v" => Expr.var (α := ℕ)
local notation "c" => Expr.const (α := ℕ)
local notation "H" => c first
local notation "T" => c second
local notation "I" => c Term.identity

def certificate (d t : E) :=
  let row := put (dot d T) (dot d H)
  let z := mark (c .bottom)
  let u := bin t T H
  let f x := bin (c .b) u (dot (c .box) x)
  let diag := atom (sub t I) (mark I)
  let strict := atom (sub u z) z
  let both := atom (f T) (f H)
  seq row (put (dot diag T) (put strict both))

def agreement (d q : E) :=
  let x := dot H T
  let m := atom (bin (c boxed) H x) x
  let t := dot q (put H (dot T T))
  let both := put (imp m t) (imp t m)
  deny (Raw.neg (imp (dot d H) both))

def collect : Clause Unit :=
  conclude [certificate (v 0) (v 1),ok (v 2)] (deny (agreement (v 0) (v 2))) Raw.failure

def rule : Label → Clause Unit
  | .collect => collect
  | l => Raw.rule .identity .identity l

def rules := labels.map rule

theorem same {l : Label} (e : l ≠ .collect) :
    rule l = Raw.rule .identity .identity l := by cases l <;> first | rfl | exact (e rfl).elim

theorem profile :
    List.Forall₂ Clause.profile rules
      [(0,0),(3,0),(3,0),(2,0),(2,0),(3,0),(2,0),(2,0),(1,0),(1,0),(0,0),(1,0),(3,0),(4,0)] := by
  iterate 14 refine .cons ⟨rfl,rfl,rfl⟩ ?_
  exact .nil

end Universal

end Flat

end Hstar.Observation.Completion.Reflection
