import Hstar.Oracle.WorkNames
import Std.Data.HashMap

/-!
List finite definitions for the optional constants and count syntactic
applications depending on variables. This is a spelling audit only.
Run with lake env lean --run scripts/key_forms.lean [definitions].
-/

open Hstar Hstar.Observation.Completion.Reflection Work.Alias

structure Graph where
  ids : Std.HashMap (Nat × Nat) Nat := {}
  entries : Array (Nat × Nat) := #[]

def intern : Term → StateM Graph Nat
  | .s => pure 0
  | .k => pure 1
  | .j => pure 2
  | .app f x => do
    let k := (← intern f, ← intern x)
    let g ← get
    if let some n := g.ids[k]? then return n
    let n := g.entries.size + 3
    set (Graph.mk (g.ids.insert k n) (g.entries.push k))
    return n

def node : Nat → String
  | 0 => "S"
  | 1 => "K"
  | 2 => "J"
  | i => s!"a{i}"

def apps : Term → Nat
  | .app f x => apps f + apps x + 1
  | _ => 0

/-- Distinct subexpressions that contain at least one variable. -/
def dynamic : Expr Nat → List (Expr Nat)
  | .app f x =>
    let xs := dynamic f ++ dynamic x
    if xs.isEmpty then [] else .app f x :: xs
  | .var i => [.var i]
  | .const _ => []

def count (p : Expr Nat) : Nat :=
  ((dynamic p).eraseDups.filter fun x => match x with | .app .. => true | _ => false).length

def keys : List (String × Expr Nat × Term) :=
  [("Request",Flat.Annihilator.collectRule.output,request),
   ("Substitution",Flat.Leibniz.substitute.output,substitution),
   ("Invariant",invariantBody,premise false),
   ("Conclusion",Flat.Pairs.fixed.output,result false),
   ("InvariantRev",invariantBody,premise true),
   ("ConclusionRev",Flat.Pairs.fixed.output,result true)]

def main (args : List String) : IO Unit := do
  if args.contains "definitions" then
    let (roots, g) := (keys.mapM fun k => intern k.2.2).run {}
    for (l,r) in g.entries, i in [:g.entries.size] do
      IO.println s!"{node (i+3)} = {node l} {node r}"
    for k in keys, r in roots do IO.println s!"{k.1} = {node r}"
  else
    IO.println "name original_dynamic named_dynamic expanded_apps distinct_apps"
    for (name,pattern,t) in keys do
      IO.println s!"{name} {count pattern} {width pattern} {apps t} {((intern t).run {}).2.entries.size}"
