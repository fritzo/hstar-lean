import Hstar.Projection.Casts
import Std.Data.HashMap

/-! Measure exact application sharing before equational merging.
Run with `lake env lean --run scripts/projection_sizes.lean`. -/

open Hstar Hstar.Observation.Completion
open Reflection.Work Projection
local infixl:70 " ▹ " => Term.app

/-- Count these existing definitions as leaves, using exact syntactic matches only. -/
def names : List Term :=
  [.identity,.b,.c,.w,.pair,.inl,.inr,.leastFixedPoint,.top,.bottom,.closure,.typeArrow,
   .k ▹ .identity,.c ▹ .b,.c ▹ .c,.c ▹ .identity,.c ▹ .s,.w ▹ .b]

structure Census where
  leaves : Nat := 0
  nodes : Std.HashMap (Nat × Nat) Nat := {}

def leaf (i : Nat) : StateM Census Nat := do
  modify fun s => {s with leaves := s.leaves + 1}
  return i

def record (symbols : List Term) : Term → StateM Census Nat
  | .s => leaf 0
  | .k => leaf 1
  | .j => leaf 2
  | .app f x => do
    if let some i := symbols.findIdx? (· == f ▹ x) then return ← leaf (3 + i)
    let k := (← record symbols f, ← record symbols x)
    let s ← get
    if let some n := s.nodes[k]? then return n
    let n := symbols.length + 3 + s.nodes.size
    set {s with nodes := s.nodes.insert k n}
    return n

def terms : Claim → List Term
  | .eq x y | .le x y | .nle x y => [x,y]
  | .yes _ x | .no _ x => [x]

def sizeReport (symbols : List Term) (q : Query) (steps : List Claim) : String :=
  let s := ((record symbols q.project).run {}).2
  let t := (((steps.flatMap terms).forM fun x => discard (record symbols x)).run s).2
  let extra := if steps.isEmpty then "-" else toString (t.nodes.size - s.nodes.size)
  s!"{s.leaves} {s.nodes.size} {extra}"

def report (label : String) (q control : Query) (d : Option (Deduction (truth q.project))) :
    IO Unit := do
  let steps := (d.map Deduction.steps).getD []
  let n := if steps.isEmpty then "-" else toString steps.length
  IO.println s!"{label} {n} {sizeReport names q steps} {sizeReport [] q steps}"
  IO.println s!"{label}-casts - {sizeReport names control []} {sizeReport [] control []}"

def program (t : Term) : Realizer id id (app (DataTerms.value t)) :=
  ⟨t,fun _ => rfl⟩

def main : IO Unit := do
  IO.println s!"rules {theory.length}"
  IO.println "goal steps named-leaves apps extra expanded-leaves apps extra"
  let f := Term.inl
  let g := Term.inr
  let p := program f
  let q := program g
  let mapEq := (q.map.comp p.map).onList.compare (q.comp p).map.onList
  let getEq := ((Realizer.id id).index.mapInput p).compare p.index
  let add := binaryNat (· + ·) addition read_add
  report "lists" mapEq (Cast.maps f g) (some (mapComp f g).valid)
  report "vectors" getEq (Cast.vectors f) (some (getMap f).valid)
  report "sums" (add.compare add.flip) Cast.sums (some addComm.valid)
  report "sqrt2" irrational Cast.irrational none
