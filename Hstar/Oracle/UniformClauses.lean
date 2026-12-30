module

public import Hstar.Oracle.FlatClauses
public import Hstar.Oracle.LoopDirectBounds
public import Hstar.Oracle.ParametricField

/-! # A literal comprehension clause with one input and one variable
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
namespace Uniform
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

def ask (q : E) :=
  let x := dot H T
  let m := atom (bin (c .j) H x) x
  let t := dot q (put H (dot (dot T (dot T T)) T))
  let both := put (imp m t) (imp t m)
  deny (deny (Raw.neg (imp (c Parametric.field) both)))

def collectRule : Clause Unit :=
  conclude [ok (v 0)] (ask (v 0)) Raw.failure

def rule : Label → Clause Unit
  | .collect => collectRule
  | l => Raw.rule .identity .identity l

def rules := labels.map rule

theorem same {l : Label} (e : l ≠ .collect) :
    rule l = Raw.rule .identity .identity l := by cases l <;> first | rfl | exact (e rfl).elim

theorem profile :
    List.Forall₂ Clause.profile rules
      [(0,0),(3,0),(3,0),(2,0),(2,0),(3,0),(2,0),(2,0),(1,0),(1,0),(0,0),(1,0),(1,0),(4,0)] := by
  iterate 14 refine .cons ⟨rfl,rfl,rfl⟩ ?_
  exact .nil

end Uniform

end Flat

end Hstar.Observation.Completion.Reflection
