import Hstar.Oracle.SequentSpelling
import Hstar.Oracle.GuardComparison
import Hstar.Oracle.BoardShortcut
import Hstar.Oracle.BoardTight
import Hstar.Oracle.ComplementTerms
import Std.Data.HashMap

/-!
Count expanded applications and distinct application subterms in the
verified output. Primitive S, K and J have identifiers 0, 1 and 2.
The remaining identifiers are assigned by exact structural sharing.
Run with lake env lean --run scripts/sequent_costs.lean.
-/

open Hstar Hstar.Observation.Completion
open Reflection Spelling
open Power (Pred Ctx)
open Power.Base
open Reflection.Finite (Alphabet spine)
open Formal (first second push)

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

def addZero : Pred [num] := .eq (.add Power.head .zero) Power.head
def mulZero : Pred [num] := .eq (.mul Power.head .zero) .zero
def reflN : Pred [num] := .eq Power.head Power.head
def ind : Pred [sets] := Power.inductionLaw Power.head
def existsAll : Pred [] := Power.comprehension reflN
def projectiveBody : Pred [num] :=
  .all sets (.imp (.mem (.var (.there .here)) Power.head)
    (.mem (.var (.there .here)) Power.head))
def projective : Pred [] := Power.comprehension projectiveBody

open Reflection.Finite (GuardStyle)

def guards : List (String × GuardStyle) :=
  [("full",.witness),("direct",.direct),("fold",.fold),("fix",.fixed)]

def compareGoal (a : Alphabet) {Γ : Ctx} (name : String) (p : Pred Γ) : IO Unit := do
  for (l,style) in guards do
    let d := Raw.dataAt a style
    let left := env d Γ
    let right := query a d p
    IO.println s!"{name} {l} {d.rank} {left.rank} {right.rank} {stats [left.key,right.key]}"

def alphabet (a : Alphabet) : IO Unit := do
  for (l,style) in guards do
    IO.println s!"guard {l} {stats [(Raw.dataAt a style).key]}"
  IO.println "goal spelling guard hypothesis conclusion applications distinct"
  compareGoal a "reflexive" reflN
  compareGoal a "universal" (.all num reflN)
  compareGoal a "addition" addZero
  compareGoal a "multiplication" mulZero
  compareGoal a "induction" ind
  compareGoal a "collection" existsAll
  compareGoal a "nested" projective


/-- Endpoints of the helper facts needed by the left projection
proof. Intermediate expressions inside a key are counted as subterms. -/
def projectionSupport (m n : Nat) : List Term := Id.run do
  let lo := min m n
  let hi := max m n
  let mut ts := [push (stage m) (stage n), push (stage hi) (Merge.merge m n)]
  for j in [:hi+1] do
    ts := stage j :: ts
    if j % 2 == hi % 2 then
      ts := Merge.same j :: ts
    if j < hi && lo < hi then
      ts := Merge.promoteOne j :: ts
    if lo ≤ j then
      ts := push (stage lo) (stage j) :: Merge.pad (j-lo) lo :: ts
  return ts

def negs : Nat → Raw → Raw
  | 0, p => p
  | n+1, p => (negs n p).neg

def projection (m n : Nat) : IO Unit := do
  let p := negs m (Raw.eq first second)
  let q := negs n (Raw.eq second first)
  let endpoints := [(p.meet q).key,p.key]
  let extra := projectionSupport m n
  let goal := (count endpoints).nodes.size
  let complete := (count (endpoints ++ extra)).nodes.size
  IO.println s!"{m} {n} {goal} {complete-goal} {complete}"

open Reflection.Finite (shortStep shortGoal longStep longGoal)

def totalCost (a : Alphabet) : IO Unit := do
  let small := [(shortStep a a.prev).key,(shortGoal a).key]
  IO.println s!"compact total {stats small}"
  for (l,s) in guards do
    let b := { a with style := s }
    let x := longStep b b.prev
    let y := longGoal b
    let big := [x.key,y.key]
    let extra := (count (big ++ small)).nodes.size - (count big).nodes.size
    IO.println s!"total {l} {x.rank} {y.rank} {stats big} extra {extra}"

def ordinary (d q : Raw) : Raw × List Term :=
  let u := Raw.zeros first (Term.comp first second)
  let v := q.pull (push first (Term.comp second second))
  let left := u.imp v
  let right := v.imp u
  let both := left.meet right
  let agree := Raw.every d both
  let support := projectionSupport u.rank v.neg.rank ++
    projectionSupport v.rank u.neg.rank ++ projectionSupport left.rank right.rank ++
    projectionSupport d.rank both.neg.rank
  (agree, support)

def tightSupport (n : Nat) : List Term :=
  projectionSupport 0 n ++ projectionSupport (n+1) (n+1) ++
    ((List.range (n+1)).map Merge.promoteOne)

def compareWitness (a : Alphabet) (q : Raw) : IO Unit := do
  let (old, support) := ordinary (Raw.data a) q
  let small := Board.small a q
  let short := tightSupport q.rank
  let pack := push first second
  let oldTerms := (old.pull pack).key :: support
  let newTerms := (small.pull pack).key :: short
  let oldN := (count oldTerms).nodes.size
  let newN := (count newTerms).nodes.size
  let both := (count (old.key :: small.key :: oldTerms ++ newTerms)).nodes.size
  IO.println s!"{q.rank} {old.rank} {small.rank} {oldN} {newN} {both}"

def compareChecks (a : Alphabet) : IO Unit := do
  IO.println "body ordinaryRank tightRank ordinary tight withConversion"
  for n in [0,1,2,3,4,5,6,7,8] do
    compareWitness a (negs n (Raw.eq first second))
  IO.println "nonzero with parameter"
  compareWitness a (Agreement.nonzero first second)
  let check := Complement.request a.orbitTerm .identity
  IO.println s!"strict mask {check.rank} {stats [check.key]}"

/-- Additional endpoints for one instance of the collection rule.
This includes the four conjunctions in its agreement premise. -/
def agreementCost (a : Alphabet) (label : String) (body : Pred [num]) : IO Unit := do
  for (l,s) in guards do
    let d := Raw.dataAt a s
    let p := query a d (Power.comprehension body)
    let q := query a d body
    let (agree, support) := ordinary d q
    let goal := [Raw.unit.key,p.key]
    let premise := [(agree.pull (push first second)).key,(p.pull second).key]
    let support := stage p.rank :: support
    let base := (count goal).nodes.size
    let combined := (count (goal ++ premise)).nodes.size
    let complete := (count (goal ++ premise ++ support)).nodes.size
    IO.println s!"{label} {l} {base} {combined-base} {complete-combined} {complete}"

def main : IO Unit := do
  IO.println "tree spine"
  alphabet (spine .identity .k)
  totalCost (spine .identity .k)
  IO.println "body guard goal premise helpers total"
  agreementCost (spine .identity .k) "reflexive" reflN
  agreementCost (spine .identity .k) "quantified" projectiveBody
  compareChecks (spine .identity .k)
  IO.println "m n goal extra total"
  for (m,n) in [(0,0),(0,1),(1,1),(1,2),(2,2),(0,4),(4,4),(0,8),(8,8),(0,16)] do
    projection m n
