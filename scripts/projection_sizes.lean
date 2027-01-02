import Hstar.HOL.Coherence
import Hstar.Projection.Casts
import Hstar.Projection.Certificates
import Hstar.Projection.Coherence
import Hstar.Projection.Descent
import Hstar.Projection.Streams
import Hstar.Projection.Polynomial
import Std.Data.HashMap

/-! Measure exact application sharing before equational merging.
Run with `lake env lean --run scripts/projection_sizes.lean`. Use --panel for the HOL comparison. -/

open Hstar Hstar.Observation.Completion
open Reflection.Work Projection
local infixl:70 " ▹ " => Term.app

/-- Count these existing definitions as leaves, using exact syntactic matches only. -/
def alphabet : List (Term × String) :=
  [(.identity,"I"),(.b,"B"),(.c,"C"),(.w,"W"),(.pair,"PAIR"),(.inl,"INL"),(.inr,"INR"),
   (.leastFixedPoint,"Y"),(.top,"TOP"),(.bottom,"BOT"),(.closure,"V"),(.typeArrow,"ARROW"),
   (.k ▹ .identity,"F"),(.c ▹ .b,"CB"),(.c ▹ .c,"CC"),(.c ▹ .identity,"CI"),
   (.c ▹ .s,"CS"),(.w ▹ .b,"WB")]

def names := alphabet.map Prod.fst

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

/-- Only the heterogeneous transport in these two deductions uses a pair
as the first slot. Count occurrences, including repeats, before sharing. -/
def transportReport {p : Claim} (label : String) (d : Deduction p) : IO Unit := do
  let calls := (usage d).2.countP (fun t => pairRoot t.1)
  -- Presentation.Trace.packed_steps and Presentation.Trace.free.
  let saved := calls * (31 - 16)
  IO.println s!"{label} {calls} transports, {d.steps.length} steps, {d.steps.length - saved} after substitution"

def logicalReport : IO Unit := do
  IO.println s!"unified {bundle.length} alternative {alternative.length}"
  IO.println "terms named machine expanded (leaves/distinct applications)"
  IO.println s!"machine {cost [TraceTest.machine]}"
  IO.println s!"state {cost (terms state.certificate)}"
  IO.println s!"evaluate {cost [evaluateTrace]}"
  let base := terms (Reflection.FirstOrder.Key.query premise)
  let goal := Reflection.FirstOrder.Key.term (assertion law)
  IO.println s!"unlinked {cost base}"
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
  showForm "shared" Representation.linked
  showForm "linked" Representation.levels
  let showTerm (name : String) (p : Reflection.FirstOrder.Form 0) := do
    let s := tally (TraceTest.machine :: names) [Reflection.FirstOrder.Key.term p]
    IO.println s!"{name}-term machine {s.leaves}/{s.nodes.size}"
  showTerm "shared" Representation.linked
  showTerm "levels" Representation.levels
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

/-- Exclude any further solutions of m² + 2 = n³ for n at least four.
Only the statement size is measured. -/
def mordell : Representation.Identity :=
  let z : Representation.Poly := .succ (.succ (.succ (.succ .y)))
  ⟨false,.succ (.succ (.square .x)),.mul (.square z) z⟩

/-- Fold only exact subtrees. The two logical abbreviations are saturated. -/
def spellWith (keys : List (Term × String)) (logical : Bool) : Term → String
  | .k => "K"
  | .s => "S"
  | .j => "J"
  | .app f x =>
    match keys.lookup (f.app x) with
    | some a => a
    | none =>
      let arg := spellWith keys logical x
      let fallback := fun () => s!"APP {spellWith keys logical f} {arg}"
      match f with
      | .app b g =>
        let op := if b == Term.b then "COMP" else if b == Term.s then "SUBS"
          else if b == Term.c then "TRAN" else if b == Term.j then "JOIN" else ""
        let raw := fun () =>
          if op.isEmpty then fallback () else s!"{op} {spellWith keys logical g} {arg}"
        if !logical then raw () else
          match g, x with
          | .k, .app (.app _ (.app _ a)) c =>
            if f.app x == Reflection.Flat.Spell.atom a c then
              s!"APP APP ZEQ {spellWith keys logical a} {spellWith keys logical c}"
            else raw ()
          | .app _ a, _ =>
            if f.app x == Reflection.Formal.push a x then
              s!"APP APP ZPUSH {spellWith keys logical a} {arg}"
            else raw ()
          | _, _ => raw ()
      | _ => fallback ()

def spell := spellWith alphabet false

/-- Restore the previous fold spelling for a paired comparison. -/
def restore (f x : Term) :=
  match x with
  | .app (.app b (.app p z)) h =>
    if f == Term.leastFixedPoint && b == Term.b && p == Term.pair then
      f ▹ ((Term.s ▹ (Term.c ▹ Term.identity ▹ z)).comp (Term.k.comp h))
    else f ▹ x
  | _ => f ▹ x

def previous : Term → Term
  | .app f x => restore (previous f) (previous x)
  | t => t

def benchmarks : List (String × Term) :=
  let f := Term.inl
  let g := Term.inr
  [("machine",TraceTest.machine),("same-legacy",sameNat),("same",Compact.same),
   ("square-legacy",square),("square-w",Compact.sq),("square",Compact.diagonal),("mul",Compact.product),
   ("double-legacy",multiply ▹ Projection.two),("double",Compact.twice),
   ("sqrt2-legacy",originalIrrational.project),
   ("bool-ext",HOL.boolGoal.project),("cancel",HOL.cancelGoal.project),("range",HOL.rangeGoal.project),
   ("choice",HOL.Tests.choiceGoal.project),("higher",HOL.Tests.higherGoal.project),
   ("map",mapList f),("bot-map",Streams.botMap f),("add",addition),("mul-legacy",multiply),
   ("lists",(maps f g).project),("vectors",(Streams.botMapQuery f g).project),
   ("get-map",(Streams.botMapQuery f .identity).project),("scott-get",(vectors f).project),
   ("sums",sums.project),("sqrt2",irrational.project),("mordell",mordell.query.project),
   ("lists-cast",(Cast.maps f g).project),("sums-cast",Cast.sums.project),
   ("sqrt2-cast",Cast.irrational.project)]

def printTerms : IO Unit := do
  for (label,t) in benchmarks do
    IO.println s!"{label}\t{spell t}"
    if t != previous t then IO.println s!"{label}-old\t{spell (previous t)}"

/-- One row per program or validity goal, in three nested vocabularies. -/
def printPanel : IO Unit := do
  let z2 := [(Reflection.Formal.first,"ZHD"),(Reflection.Formal.second,"ZTL")] ++ alphabet
  let hol := (TraceTest.machine,"MACHINE") :: z2
  let programs := [("table",HOL.table),("diag",HOL.diag),("fst",HOL.fst),
    ("pick",HOL.Tests.pick),("functional",HOL.Tests.output .functional .single),
    ("add",addition),("mul",Compact.product),("sameNat",Compact.same),
    ("mapList",mapList .inl),("botMap",Streams.botMap .inl)]
  let goals := ["bool-ext","cancel","sums","lists","choice","sqrt2","higher"]
  IO.println "name\tskja\tz2\thol"
  for (label,t) in programs ++ benchmarks.filter (fun b => goals.contains b.1) do
    IO.println s!"{label}\t{spell t}\t{spellWith z2 true t}\t{spellWith hol true t}"

def main (args : List String) : IO Unit := do
  if args == ["--panel"] then return ← printPanel
  if args == ["--terms"] then return ← printTerms
  unless args.isEmpty do throw (IO.userError "expected --panel, --terms or no arguments")
  IO.println s!"rules {theory.length}"
  IO.println "goal steps named-leaves apps extra expanded-leaves apps extra"
  let f := Term.inl
  let g := Term.inr
  let p := program f
  let q := program g
  let mapEq := (q.map.comp p.map).onList.compare (q.comp p).map.onList
  let getEq := ((Realizer.id id).index.mapInput p).compare p.index
  let vec := (Streams.afterMap p q).compare (Streams.index (q.comp p))
  let vecProof := (Streams.botMapComp f g).valid
  let add := binaryNat (· + ·) addition read_add
  report "lists" mapEq (Cast.maps f g) (some (mapComp f g).valid)
  IO.println s!"vectors {vecProof.steps.length} {sizeReport names vec vecProof.steps} {sizeReport [] vec vecProof.steps}"
  report "scott-get" getEq (Cast.vectors f) (some (getMap f).valid)
  report "sums" (add.compare add.flip) Cast.sums (some addComm.valid)
  report "sqrt2" irrational Cast.irrational none
  let localReport (label : String) (q : Query) (d : Deduction (truth q.project)) := do
    IO.println s!"{label} {d.steps.length} {sizeReport names q d.steps} {sizeReport [] q d.steps}"
  localReport "bool-ext" HOL.boolGoal HOL.boolExample.valid
  localReport "cancel" HOL.cancelGoal HOL.cancelExample.valid
  localReport "choice" HOL.Tests.choiceGoal HOL.Tests.pickEq.valid
  localReport "higher" HOL.Tests.higherGoal (HOL.Tests.pickEq.arg .box).valid
  localReport "range" HOL.rangeGoal (HOL.projectTwice HOL.cancelExample).valid

  IO.println "goal conversions conditional pair-roots pair-extra machine-leaves apps extra"
  traceReport "lists" mapEq (mapComp f g).valid
  traceReport "vectors" vec vecProof
  traceReport "scott-get" getEq (getMap f).valid
  traceReport "add-zero" ⟨.bind Projection.next .k .result,.c ▹ addition ▹ .k,.identity⟩ addZero.valid
  traceReport "sums" (add.compare add.flip) addComm.valid
  transportReport "lists" (mapComp f g).valid
  transportReport "sums" addComm.valid
  logicalReport
  representationReport
  descentReport
  streamReport
  IO.println "paired measurements (leaves/distinct applications)"
  for (label,t) in benchmarks do
    IO.println s!"{label} {cost [t]}"
    if t != previous t then IO.println s!"{label}-old {cost [previous t]}"
