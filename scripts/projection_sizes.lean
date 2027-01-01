import Hstar.Projection.Casts
import Hstar.Projection.Certificates
import Hstar.Projection.Coherence
import Hstar.Projection.Descent
import Hstar.Projection.Streams
import Hstar.Projection.Polynomial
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

/-- Count conversions and collect the actual two slots at conditional equation steps. -/
def usage {p : Claim} (d : Deduction p) : Nat × List (Term × Term) :=
  match d with
  | .refl _ | .fact .. => (0,[])
  | .convert _ => (1,[])
  | .symm a => usage a
  | .fire _ σ _ a =>
    let (n,l) := usage a
    match p with
    | .eq .. => (n,(σ 0,σ 1) :: l)
    | _ => (n,l)
  | .trans a b | .ap a b =>
    let (m,l) := usage a
    let (n,r) := usage b
    (m+n,l ++ r)

def pairRoot : Term → Bool
  | .app (.app op _) _ => op == .pair
  | _ => false

def tally (symbols ts : List Term) : Census :=
  ((ts.forM fun t => discard (record symbols t)).run {}).2

def cost (ts : List Term) : String :=
  let count (l : List Term) :=
    let s := tally l ts
    s!"{s.leaves}/{s.nodes.size}"
  s!"{count names} {count (TraceTest.machine :: names)} {count []}"

def traceReport (label : String) (q : Query) (d : Deduction (truth q.project)) : IO Unit := do
  let (n,slots) := usage d
  let pairs := ((slots.flatMap fun (x,y) => [x,y]).filter pairRoot).eraseDups
  let s := tally names [q.project]
  let t := tally names (q.project :: pairs)
  let m := sizeReport (TraceTest.machine :: names) q d.steps
  IO.println s!"{label} {n} {slots.length} {pairs.length} {t.nodes.size - s.nodes.size} {m}"

open Projection.Unified

def logicalReport : IO Unit := do
  IO.println s!"unified {bundle.length} alternative {alternative.length}"
  IO.println "terms named machine expanded (leaves/distinct applications)"
  IO.println s!"machine {cost [TraceTest.machine]}"
  IO.println s!"state {cost (terms state.certificate)}"
  IO.println s!"swap {cost (terms swap.certificate)}"
  IO.println s!"both {cost (terms state.certificate ++ terms swap.certificate)}"
  let base := terms (Reflection.FirstOrder.Key.query premise)
  let goal := Reflection.FirstOrder.Key.term (assertion law)
  IO.println s!"levels {cost base}"
  IO.println s!"substitution {cost [goal]}"
  IO.println s!"combined {cost (goal :: base)}"
  IO.println s!"sums-tests {cost [Reflection.FirstOrder.Key.term (tests sums)]}"
  IO.println s!"sqrt2-machine {sizeReport (TraceTest.machine :: names) irrational []}"

def representationReport : IO Unit := do
  let showForm (name : String) (p : Reflection.FirstOrder.Form 0) := do
    let s := tally (TraceTest.machine :: names) (terms (Reflection.FirstOrder.Key.query p))
    IO.println s!"{name} machine {s.leaves}/{s.nodes.size}"
  showForm "basic" Arithmetic.basic
  showForm "minimal" Arithmetic.minimal
  showForm "elementary" Arithmetic.elementary
  showForm "linked" Representation.levels
  let p := Representation.rootTwo
  showForm "internal-sqrt2" (Representation.Identity.assertion p.sentence)
  IO.println s!"compiled-sqrt2 {cost [p.query.project]}"
  IO.println s!"compiled-sums {cost [Representation.commutes.query.project]}"

def descentReport : IO Unit := do
  let laws := terms Descent.splitLaw.certificate
  let cases := ((Descent.splitLaw.family Descent.inputs).inputs.take 3).map terms
  IO.println s!"descent {cost laws}"
  for (ts,i) in cases.zipIdx 1 do
    IO.println s!"parity-{i} {cost ts}"
  IO.println s!"descent-with-cases-and-goal {cost (irrational.project :: laws ++ cases.flatten)}"

def streamReport : IO Unit := do
  let f := Term.inl
  let g := Term.inr
  IO.println "=== pair-stream comparison ==="
  IO.println "goal steps named-leaves apps extra expanded-leaves apps extra"
  let bMap := Streams.botMapQuery f g
  let fMapQ := Streams.fMapQuery f g
  let fGetQ := Streams.fGetQuery f
  let line (label : String) (q : Query) (d : Deduction (truth q.project)) : IO Unit := do
    let steps := d.steps
    IO.println s!"{label} {steps.length} {sizeReport names q steps} {sizeReport [] q steps}"
  line "scott-lists" (maps f g) (mapComp f g).valid
  line "f-lists" fMapQ (Streams.fMapComp f g).valid
  line "bot-vec-map" bMap (Streams.botMapComp f g).valid
  line "scott-vectors" (vectors f) (getMap f).valid
  line "f-vectors" fGetQ (Streams.fGetMap f).valid
  IO.println "goal conversions conditional pair-roots pair-extra machine-leaves apps extra"
  traceReport "scott-lists" (maps f g) (mapComp f g).valid
  traceReport "f-lists" fMapQ (Streams.fMapComp f g).valid
  traceReport "bot-vec-map" bMap (Streams.botMapComp f g).valid
  traceReport "scott-vectors" (vectors f) (getMap f).valid
  traceReport "f-vectors" fGetQ (Streams.fGetMap f).valid
  IO.println "term named machine expanded (leaves/distinct applications)"
  IO.println s!"scott-data3 {cost [Streams.scottData3 .identity .k .s]}"
  IO.println s!"f-data3 {cost [Streams.streamData3 (.k ▹ .identity) .identity .k .s]}"
  IO.println s!"bot-data3 {cost [Streams.streamData3 .bottom .identity .k .s]}"
  IO.println s!"scott-map {cost [mapList f]}"
  IO.println s!"f-map {cost [Streams.fMap f]}"
  IO.println s!"bot-map {cost [Streams.botMap f]}"
  IO.println s!"scott-obs {cost [lists]}"
  IO.println s!"f-obs {cost [Streams.fStreams]}"
  IO.println s!"bot-obs {cost [Streams.botStreams]}"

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

  IO.println "goal conversions conditional pair-roots pair-extra machine-leaves apps extra"
  traceReport "lists" mapEq (mapComp f g).valid
  traceReport "vectors" getEq (getMap f).valid
  traceReport "sums" (add.compare add.flip) addComm.valid
  logicalReport
  representationReport
  descentReport
  streamReport
