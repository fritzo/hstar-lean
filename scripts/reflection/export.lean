import Hstar.Oracle.BoardTight
import Hstar.Oracle.BoardComplement
import Hstar.Oracle.InsertionTerms
import Std.Data.HashMap

/-!
Export closed finite programs as one shared application graph.
The last group supplies independent reference outputs for tests.
-/

open Hstar Hstar.Observation.Completion
open Reflection Spelling Formal DataTerms
open Reflection.Finite (spine unc)
open Power.Base

structure Graph where
  idx : Std.HashMap (Nat × Nat) Nat := {}
  pairs : Array (Nat × Nat) := #[]

def record : Term → StateM Graph Nat
  | .s => pure 0
  | .k => pure 1
  | .j => pure 2
  | .app f x => do
    let k := (← record f, ← record x)
    let s ← get
    match s.idx[k]? with
    | some n => pure n
    | none =>
      let n := s.pairs.size + 3
      set (Graph.mk (s.idx.insert k n) (s.pairs.push k))
      pure n

def benchRoots : List (String × Term) :=
  let a := spine .identity .k
  let d := Raw.data a
  let q := Agreement.nonzero first second
  let body : Power.Pred [num] := .eq (.add Power.head .zero) Power.head
  let b := Raw.zeros first (Term.comp first second)
  let c := q.pull (push first (Term.comp second second))
  [("I",.identity),("B",.b),("C",.c),("pair",.pair),("bot",.bottom),("top",.top),
    ("div",.div),("hd",first),("tl",second),("unc",unc),("curry",curry),
    ("inl",.inl),("inr",.inr),("scan",Insertion.scanTerm),
    ("base",Merge.promoteBase),("zero",Merge.zero),("one",Merge.one),
    ("seed",a.z),("next",a.s),("decoder",a.k),("prev",a.prev),("fold",a.fold),
    ("orbit",a.orbitTerm),("guard",a.guardTerm),("data",d.body),
    ("tag",a.inspect .top),("cancel",a.inspect .identity),
    ("add",add a),("mul",mul a),
    ("ref_unit",Raw.unit.key),("ref_fail",Raw.absurd.key),
    ("ref_empty",Term.app .inl .identity),("ref_node",Insertion.nodeTerm .identity .k),
    ("ref_long",(Finite.longStep a a.prev).key),("ref_goal",(Finite.longGoal a).key),
    ("ref_short",(Finite.shortStep a a.prev).key),("ref_done",(Finite.shortGoal a).key),
    ("ref_check",(Complement.request a.orbitTerm .identity).key),
    ("ref_agree",(Raw.every d ((b.imp c).meet (c.imp b))).key),
    ("ref_tight",(Board.small a q).key),
    ("ref_add",(query a d body).key),("ref_env",(env d [num]).key),
    ("ref_merge",Merge.merge 2 5),("ref_pad",Merge.pad 3 2),("ref_same",Merge.same 5)]

def main : IO Unit := do
  let build : StateM Graph (List (String × Nat)) := benchRoots.mapM fun r => do
    let k ← record r.2
    pure (r.1,k)
  let (roots,s) := build.run {}
  for (f,x) in s.pairs do IO.println s!"{f} {x}"
  for (name,k) in roots do IO.println s!"{name} {k}"
