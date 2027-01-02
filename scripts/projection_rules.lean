import Hstar.HOL.Presentation

/-! Print the linked inventory in prefix order. The delta uses the existing
five-tag vocabulary. Pass --local for conditional trace rules, --delta for
only the additional rules, or --definitions for MACHINE. Higher-order logic
uses --hol --definitions, --hol --unary and --hol --delta. With --small,
omit the six closed Boolean and numerical sequents. The remaining rules
still include the entire proof-transfer basis. -/

open Hstar Hstar.Observation.Completion
open Reflection Projection Schema Unified
open Work.Signed.Native (Law)
local notation "E" => Expr ℕ

def symbols : List (Term × String) :=
  [(TraceTest.machine,"MACHINE"),(FirstOrder.Key.pair,"ZPUSH"),(FirstOrder.Key.equal,"ZEQ"),
   (FirstOrder.Key.bind,"ZDENY"),(FirstOrder.Key.negative,"ZNEG"),
   (FirstOrder.Key.implies,"ZIMP"),(FirstOrder.Key.universal,"ZALL"),
   (Formal.first,"ZHD"),(Formal.second,"ZTL"),(Finite.unc,"ZUNC"),
   (.identity,"I"),(.b,"B"),(.c,"C"),(.w,"W"),(.pair,"PAIR"),(.inl,"INL"),(.inr,"INR"),
   (.leastFixedPoint,"Y"),(.top,"TOP"),(.bottom,"BOT"),(.app .k .identity,"F"),
   (.app .c .b,"CB"),(.app .c .identity,"CI"),(.app .c .c,"CC"),(.app .c .s,"CS"),
   (.app .w .b,"WB")]

inductive Tree where
  | key (name : String)
  | bin (name : String) (left right : Tree)
  deriving BEq

namespace Tree
def text : Tree → String
  | .key s => s
  | .bin b x y => s!"{b} {x.text} {y.text}"

def one (s : String) := bin "APP" (key s)
def two (s : String) (x : Tree) := bin "APP" (one s x)

def atom (x y : Tree) :=
  if x == one "K" (.key "BOT") && x == y then key "ZTRUE"
  else if x == one "K" (.key "BOT") && y == one "K" (.key "TOP") then key "ZFALSE"
  else two "ZEQ" x y

def neg : Tree → Tree
  | .bin "APP" (.bin "APP" (.key "ZPUSH") p) (.bin "APP" (.key "ZNEG") q) =>
    two "ZIMP" p q
  | p => one "ZNEG" p

def deny : Tree → Tree
  | .bin "COMP" p (.key "ZTL") => neg p
  | .bin "APP" (.key "ZNEG") p => one "ZALL" p
  | p => one "ZDENY" p

def compose : Tree → Tree → Tree
  | .key "ZHD", .key "ZHD" => key "ZLEFT"
  | .key "ZTL", .key "ZHD" => key "ZRIGHT"
  | .key "K", .bin "APP" (.bin "APP" (.key "ZPUSH") x) y => atom x y
  | .key "K", .bin "COMP" (.key "K") (.bin "APP" (.key "ZUNC") p) => deny p
  | f, x => bin "COMP" f x

def apply : Tree → Tree → Tree
  | .bin "APP" (.key "B") f, x => compose f x
  | .bin "APP" (.key "S") (.bin "COMP" (.key "PAIR") p), q => two "ZPUSH" p q
  | .bin "APP" (.key "S") (.bin "APP" (.key "K") (.key "S")), .key "K" => key "B"
  | .bin "APP" (.key "S") (.bin "APP" (.key "K") f), .bin "APP" (.key "K") x =>
    one "K" (bin "APP" f x)
  | .bin "APP" (.key "S") (.bin "APP" (.key "K") f), x => compose f x
  | .bin "APP" (.key "S") f, .bin "APP" (.key "K") x => bin "TRAN" f x
  | .bin "APP" (.key "S") f, x => bin "SUBS" f x
  | .bin "APP" (.key "C") f, x => bin "TRAN" f x
  | .bin "APP" (.key "J") f, x => bin "JOIN" f x
  | f, x => bin "APP" f x
end Tree

def term : Term → Tree
  | .s => .key "S"
  | .k => .key "K"
  | .j => .key "J"
  | .app f x => match symbols.lookup (f.app x) with
    | some name => .key name
    | none => (term f).apply (term x)

def expr : E → Tree
  | .const t => term t
  | .var i => .key (["x","y","z","w"][i]?.getD s!"x{i}")
  | .app f x => (expr f).apply (expr x)

def lit : Literal → IO String
  | .eq x y => pure s!"EQUAL {(expr x).text} {(expr y).text}"
  | .le x y => pure s!"LESS {(expr x).text} {(expr y).text}"
  | .nle x y => pure s!"NLESS {(expr x).text} {(expr y).text}"
  | .valid x => pure s!"Z2VALID {(expr x).text}"
  | .proof x => do
    let .bin "APP" (.bin "APP" (.key "ZPUSH") p) q := expr x
      | throw (IO.userError "unrecognized sequent")
    if p == q then return s!"Z2FORM {p.text}"
    return s!"Z2SEQ {p.text} {q.text}"

def closedLaw (l : Law) :=
  s!"Z2SEQ {(term (Law.context l.inputs)).text} {(term l.output.body).text}"

def splitKey (x : String) := s!"Z2SEQ COMP ZHD {x} COMP ZTL {x}"

-- Pin the clauses for which the binary presentation changes the variables
-- or replaces a packed proof with a named assertion.
open Work Flat in
example : [9,10,13,18,19].map (fun i => Representation.draft[i]?) =
    [FoldPair.chain true, FoldPair.both true, Single.pull, Pairs.fixed,
      Annihilator.collectRule].map (fun r => some (rule (Mixed.plain r))) := rfl

example : Representation.draft[21]? =
    some ⟨[],.proof (.const (Formal.push Flat.Spell.top Handoff.levelsTerm))⟩ := rfl
example : HOL.draft[21]? =
    some ⟨[],.proof (.const (Formal.push Flat.Spell.top HOL.modelTerm))⟩ := rfl
example : Representation.draft[28]? = Schema.traces[0]? := rfl
example : Representation.draft[29]?.map Clause.family = some sameState := rfl
example : Representation.draft[30]?.map Clause.family = some changeOutput := rfl

def line (model : String) (direct : Bool) (i : Nat) (r : Clause) : IO String := do
  match i with
  | 10 => return "Z2SEQ x y, Z2SEQ y z |- Z2SEQ x z"
  | 11 => return "Z2SEQ x y, Z2SEQ x z |- Z2SEQ x APP APP ZPUSH y z"
  | 14 => return "Z2SEQ x y, Z2FORM COMP x z, Z2FORM COMP y z |- Z2SEQ COMP x z COMP y z"
  | 19 => return splitKey "APP APP ZPRE x y" ++ " |- " ++ splitKey "APP APP ZPOST x y"
  | 20 => return "Z2FORM x |- " ++ splitKey "APP ZREQUEST x"
  | 22 => return s!"Z2VALID {model}"
  | 29 => if !direct then return closedLaw state
  | _ => pure ()
  let h ← r.premises.mapM lit
  return (if h.isEmpty then "" else String.intercalate ", " h ++ " |- ") ++ (← lit r.conclusion)

def rest (model : String) := [
  "Z2SEQ APP APP ZEQ x APP K BOT COMP INR x",
  "Z2SEQ COMP INR x APP APP ZEQ x APP K BOT",
  "Z2FORM x |- Z2SEQ APP ZNEG x COMP INL x",
  "Z2FORM x |- Z2SEQ COMP INL x APP ZNEG x",
  s!"NLESS TOP {model}", s!"NLESS {model} BOT",
  s!"NLESS TOP APP {model} x", s!"NLESS APP {model} x BOT",
  "NLESS TOP MACHINE", "NLESS MACHINE BOT",
  "NLESS TOP APP MACHINE x", "NLESS APP MACHINE x BOT",
  "NLESS TOP APP APP MACHINE x y", "NLESS APP APP MACHINE x y BOT",
  "LESS APP MACHINE x APP MACHINE y |- LESS x y",
  "NLESS TOP APP APP APP MACHINE x y TOP",
  "NLESS APP APP APP MACHINE x y BOT BOT"]

def origin (i : Nat) : String :=
  if i == 22 || (29 ≤ i && i ≤ 31) || 38 ≤ i then "delta"
  else if i ≤ 6 || i == 8 || i == 9 then "basis"
  else if i == 13 then "shortcut"
  else if [7,12,17,18,19,20,21].contains i then "derived"
  else "shared"

/-- Standalone observations of the Scott domain. No extra numerical key. -/
def localHOL : List String :=
  let n := "TRAN APP MACHINE APP K INR K"
  let num := s!"APP ZALL APP APP ZIMP APP APP ZEQ COMP {n} ZLEFT COMP {n} ZRIGHT APP APP ZEQ SUBS ZLEFT ZTL SUBS ZRIGHT ZTL"
  let add := "APP Y COMP APP PAIR I APP B APP B INR"
  let mul := s!"COMP Y COMP APP B APP PAIR K COMP B {add}"
  let prior := s!"APP ZALL APP APP ZIMP COMP {num} ZLEFT APP APP ZIMP COMP {num} ZRIGHT APP APP ZIMP APP APP ZEQ COMP ZHD ZTL COMP INR SUBS COMP {add} ZLEFT ZRIGHT COMP INR SUBS COMP ZTL ZTL ZLEFT"
  let binary := fun op : String =>
    s!"Z2SEQ APP APP ZPUSH COMP {num} ZHD COMP {num} ZTL COMP {num} SUBS COMP {op} ZHD ZTL"
  let bool := "APP APP P APP A COMP APP CB SUBS COMP B COMP B CB CB COMP B COMP B B SUBS SUBS I TRAN TRAN I K TOP TRAN TRAN I TOP F"
  let t := "APP APP ZPUSH ZHD ZTL"
  let step := "APP APP ZEQ COMP APP CB x B COMP APP CB y CB"
  let ran := "COMP y x"
  let cancel := "EQUAL COMP x y I"
  ["Z2FORM x |- Z2SEQ APP APP ZPUSH APP APP ZEQ ZLEFT ZRIGHT APP ZNEG APP ZNEG COMP x APP APP ZPUSH ZRIGHT ZTL COMP x APP APP ZPUSH ZLEFT ZTL",
   s!"LESS COMP x y I |- LESS COMP {ran} {ran} {ran}",
   s!"{cancel} |- EQUAL COMP {ran} {ran} {ran}",
   "CLOSURE x, Z2SEQ APP APP ZEQ x I APP APP ZEQ y I |- EQUAL COMP y x x",
   s!"EQUAL APP {t} x APP APP PAIR APP x K APP x F",
   s!"Z2SEQ APP APP ZPUSH APP APP ZEQ COMP {t} ZHD COMP {t} ZTL APP APP ZPUSH APP APP ZEQ SUBS ZHD BOT SUBS ZTL BOT APP APP ZEQ SUBS ZHD TOP SUBS ZTL TOP APP APP ZEQ COMP APP CB {bool} ZHD COMP APP CB {bool} ZTL",
   s!"Z2FORM {step} |- Z2SEQ {step} APP APP ZEQ COMP APP B APP MACHINE x CB COMP APP CB APP MACHINE y CB",
   "Z2SEQ COMP INR COMP y ZTL COMP INR COMP y SUBS COMP x ZHD ZTL |- Z2SEQ COMP INR y APP APP ZEQ APP APP MACHINE x y APP APP MACHINE x BOT",
   s!"Z2VALID COMP {num} APP K K",s!"Z2SEQ {num} COMP {num} INR",binary add,binary mul,
   s!"Z2SEQ APP ZALL APP APP ZIMP APP APP ZPUSH COMP {num} ZHD {prior} COMP INR SUBS ZTL ZHD APP ZALL APP APP ZIMP COMP {num} ZHD COMP INR SUBS ZTL ZHD"]

def main (args : List String) : IO Unit := do
  if args == ["--hol","--unary"] then
    for fact in ["DETERMINISTIC MACHINE", "DETERMINISTIC HOLMODEL",
        "DETERMINISTIC APP HOLMODEL x", "NSTRICT MACHINE", "NSTRICT APP MACHINE x",
        "NSTRICT APP APP MACHINE x y", "NSTRICT HOLMODEL", "STRICT APP HOLMODEL x",
        "DETERMINISTIC ZIFF", "DETERMINISTIC ZGUARD"] do
      IO.println fact
    for name in ["ZIFF","ZGUARD"] do
      for t in [name,s!"APP {name} x",s!"APP APP {name} x y"] do
        IO.println s!"NLESS TOP {t}"
        IO.println s!"NLESS {t} BOT"
        IO.println s!"NSTRICT {t}"
      IO.println s!"NLESS TOP APP APP APP {name} x y TOP"
      IO.println s!"NLESS APP APP APP {name} x y BOT BOT"
    return
  if args == ["--definitions"] || args == ["--hol","--definitions"] then
    let .app f x := TraceTest.machine | throw (IO.userError "expected an application")
    IO.println s!"EQUAL MACHINE {((term f).apply (term x)).text}"
    if args.contains "--hol" then
      IO.println "EQUAL ZIFF SUBS COMP S COMP APP B ZPUSH ZIMP APP C ZIMP"
      IO.println "EQUAL ZGUARD COMP APP B ZALL COMP ZIMP COMP TRAN ZEQ COMP CI ZHD COMP TRAN S ZHD APP B ZTL"
      IO.println s!"EQUAL HOLMODEL {HOL.Presentation.Code.sentence.text}"
    return
  unless args.all (["--local","--delta","--hol","--small"].contains ·) do
    throw (IO.userError "expected --definitions, --hol --unary or [--local] [--delta] [--hol]")
  let hol := args.contains "--hol"
  if args.contains "--small" && !hol then throw (IO.userError "--small requires --hol")
  let model := if hol then "HOLMODEL" else "LEVELS"
  let clauses := if hol then HOL.draft else Representation.draft
  unless clauses.length == 33 do throw (IO.userError "review changed rule positions")
  let last := 34 + (rest model).length
  let emit (i : Nat) (s : String) : IO Unit := do
    if args.contains "--delta" then
      if origin i == "delta" || origin i == "shortcut" then
        IO.println ""
        match s.splitOn " |- " with
        | [p,q] =>
          let ps := p.splitOn ", "
          for t in ps do IO.println t
          let width := ps.foldl (fun n t => max n t.length) q.length
          IO.println (String.ofList (List.replicate width '-'))
          IO.println q
        | [_] => IO.println s
        | _ => throw (IO.userError "malformed rule")
    else IO.println s!"{i}. [{origin i}] {s}"
  for (r,i) in clauses.zipIdx 1 do
    if (!hol || i != 12) && (i != 29 || !hol || args.contains "--local") then
      emit i (← line model (args.contains "--local") i r)
  for (s,i) in (rest model).zipIdx 34 do emit i s
  if hol then
    for (s,j) in localHOL.zipIdx do
      if !args.contains "--small" || (j != 5 && j < 8) then
        emit (last + j) s
