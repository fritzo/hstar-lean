import Hstar.Oracle.OmegaIterationFact
import Lean

/-!
Extract the finite syntax from the verified model assertions. The semantic
indices mention noncomputable programs. Reduction projects them away and
the two examples check the resulting terms by definitional equality.
Counts concern exact application trees and their syntactic sharing only.
Run with lake env lean scripts/omega_spelling.lean.
-/

open Hstar.Observation.Completion.Reflection

section
open Lean Meta Elab

private partial def syntaxOf (e : Expr) : MetaM Expr := do
  let v ← whnf e
  if v.isAppOfArity ``Hstar.Term.app 2 then
    return mkApp2 (mkConst ``Hstar.Term.app) (← syntaxOf v.appFn!.appArg!) (← syntaxOf v.appArg!)
  if v.isConstOf ``Hstar.Term.s || v.isConstOf ``Hstar.Term.k || v.isConstOf ``Hstar.Term.j then
    return v
  throwError "blocked at {v.getAppFn}"

elab "spelling% " e:term : term => do
  let v ← Term.elabTerm e (some (mkConst ``Hstar.Term))
  syntaxOf (← instantiateMVars v)
end

open Hstar

set_option maxHeartbeats 8000000

def simple : Term := spelling% (Term.app Work.Cover.key Omega.witness.term)
def tower : Term := spelling% (Term.app Work.Cover.key Omega.Iteration.witness.term)

example : simple = Term.app Work.Cover.key Omega.witness.term := rfl
example : tower = Term.app Work.Cover.key Omega.Iteration.witness.term := rfl

structure Census where
  apps : Nat := 0
  nodes : Std.HashMap (Nat × Nat) Nat := {}

def record : Term → StateM Census Nat
  | .s => pure 0
  | .k => pure 1
  | .j => pure 2
  | .app f x => do
    let k := (← record f, ← record x)
    let s ← get
    match s.nodes[k]? with
    | some n =>
      set {s with apps := s.apps + 1}
      pure n
    | none =>
      let n := s.nodes.size + 3
      set (Census.mk (s.apps + 1) (s.nodes.insert k n))
      pure n

def count (ts : List Term) : Census := ((ts.forM fun t => discard (record t)).run {}).2

def stats (ts : List Term) : String :=
  let s := count ts
  s!"{s.apps} {s.nodes.size}"

#eval stats [simple]
#eval stats [tower]
