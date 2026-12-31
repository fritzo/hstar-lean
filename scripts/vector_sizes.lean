import Hstar.Oracle.VectorExponential
import Hstar.Oracle.MealyLaws
import Hstar.Oracle.MealyCounter

/-!
Count distinct application subterms before equational reasoning.
Run with `lake env lean scripts/vector_sizes.lean`.
-/

open Hstar Hstar.Observation.Completion
open ScottData.LeanVec

-- As in row_spelling.lean, intern each pair of child identifiers.
abbrev Nodes := Std.HashMap (Nat × Nat) Nat

def record : Term → StateM Nodes Nat
  | .s => pure 0
  | .k => pure 1
  | .j => pure 2
  | .app f x => do
    let key := (← record f, ← record x)
    let nodes ← get
    if let some n := nodes[key]? then return n
    let n := nodes.size + 3
    set (nodes.insert key n)
    return n

def costs (ts : List Term) : Nat :=
  ((ts.forM fun t => discard (record t)).run {}).2.size

-- The generators of fixedParts, including the common basis.
def generators := [Term.b, Term.c, Term.identity, Term.app ScottData.cons Term.k,
  Term.app ScottData.cons (Term.app Term.k Term.identity), Term.app Term.s ScottData.head,
  ScottData.rest]

def counterProgram := Mealy.implementCounter.program 0
def guardTerms := [Mealy.guard.left, Mealy.guard.right]

#eval [("library", costs generators), ("pipe", costs [Mealy.pipe]),
       ("counter", costs [counterProgram]), ("projection", costs [Mealy.onlineProgram]),
       ("observer", costs [Mealy.inspect]), ("type", costs [operatorType.left, operatorType.right]),
       ("guard", costs guardTerms), ("guard + composition + counter", costs (Mealy.pipe ::
         counterProgram :: guardTerms))]

def rowsBySize (F : Arrow Bool Bool) :=
  (List.range 9).map fun n => costs [ScottData.LeanVec.compile (F n)]

#eval ("counter", rowsBySize (Mealy.asArrow _ (Mealy.counter.causal 0)))
#eval ("identity", rowsBySize Mealy.unitArrow)
#eval ("zero", rowsBySize (fun n _ => Vector.replicate n false))
