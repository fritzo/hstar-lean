import Hstar.Projection.Handoff

/-! Print the proposed binary presentation in prefix order.
Run with `lake env lean --run scripts/projection_rules.lean`. -/

open Hstar Hstar.Observation.Completion
open Reflection Projection Schema Unified
open Work.Signed.Native (Law)
local notation "E" => Expr ℕ

def symbols : List (Term × String) :=
  [(TraceTest.machine,"MACHINE"),(.identity,"I"),(.b,"B"),(.c,"C"),(.w,"W"),
   (.pair,"PAIR"),(.inl,"INL"),(.inr,"INR"),(.leastFixedPoint,"Y"),(.top,"TOP"),
   (.bottom,"BOT"),(.app .k .identity,"F"),(.app .c .b,"CB"),(.app .c .identity,"CI")]

def term : Term → String
  | .s => "S"
  | .k => "K"
  | .j => "J"
  | .app f x => match symbols.lookup (f.app x) with
    | some name => name
    | none =>
      let fallback := s!"APP {term f} {term x}"
      match f with
      | .app b g => if b == Term.b then s!"COMP {term g} {term x}" else fallback
      | _ => fallback

def expr : E → String
  | .const t => term t
  | .var i => ["x","y","z","w"][i]?.getD s!"x{i}"
  | .app (.app (.const b) g) x =>
    if b == Term.b then s!"COMP {expr g} {expr x}" else s!"APP APP {term b} {expr g} {expr x}"
  | .app f x => s!"APP {expr f} {expr x}"

def lit (guarded : Bool := false) : Literal → IO String
  | .eq x y => pure s!"EQUAL {expr x} {expr y}"
  | .le x y => pure s!"LESS {expr x} {expr y}"
  | .nle x y => pure s!"NLESS {expr x} {expr y}"
  | .valid x => pure s!"LVALID {expr x}"
  | .proof (.app (.app (.const .s) (.app (.app (.const b) (.const a)) p)) q) =>
    if b == Term.b && a == Term.pair then
      if p == q then pure s!"LFORM {expr p}"
      else if guarded then pure s!"LFORM {expr p}, LFORM {expr q}, LSEQ {expr p} {expr q}"
      else pure s!"LSEQ {expr p} {expr q}"
    else throw (IO.userError "unexpected sequent head")
  | .proof _ => throw (IO.userError "unrecognized sequent")

def closedLaw (l : Law) := s!"LSEQ {term (Law.context l.inputs)} {term l.output.body}"

def line (i : Nat) (r : Clause) : IO String := do
  match i with
  | 10 => return "LSEQ x y, LSEQ y z |- LSEQ x z"
  | 11 => return "LSEQ x y, LSEQ x z |- LSEQ x APP APP S COMP PAIR y z"
  | 14 => return "LSEQ x y, LFORM COMP x z, LFORM COMP y z |- LSEQ COMP x z COMP y z"
  | 22 => return "LVALID LEVELS"
  | 29 => return closedLaw state
  | 30 => return closedLaw swap
  | _ =>
    let h ← r.premises.mapM (lit (i == 17 || i == 19))
    return (if h.isEmpty then "" else String.intercalate ", " h ++ " |- ") ++ (← lit false r.conclusion)

def main (args : List String) : IO Unit := do
  if args == ["--definitions"] then
    match TraceTest.machine with
    | .app f x => IO.println s!"EQUAL MACHINE APP {term f} {term x}"
    | _ => throw (IO.userError "expected an application")
    IO.println s!"EQUAL LEVELS {term Handoff.levelsTerm}"
    return
  unless draft.length == 33 do throw (IO.userError "review changed rule positions")
  for (r,i) in draft.zipIdx 1 do
    IO.println s!"{i}. {← line i r}"
  IO.println "34. LSEQ COMP K APP APP S COMP PAIR x APP K BOT COMP INR x"
  IO.println "35. LSEQ COMP INR x COMP K APP APP S COMP PAIR x APP K BOT"
  let n := expr (Flat.Raw.neg (.var 0))
  IO.println s!"36. LFORM x |- LSEQ {n} COMP INL x"
  IO.println s!"37. LFORM x |- LSEQ COMP INL x {n}"
  IO.println "38. NLESS TOP LEVELS"
  IO.println "39. NLESS LEVELS BOT"
  IO.println "40. NLESS TOP APP LEVELS x"
  IO.println "41. NLESS APP LEVELS x BOT"
  IO.println "42. NLESS TOP MACHINE"
  IO.println "43. NLESS MACHINE BOT"
  IO.println "44. NLESS TOP APP MACHINE x"
  IO.println "45. NLESS APP MACHINE x BOT"
  IO.println "46. NLESS TOP APP APP MACHINE x y"
  IO.println "47. NLESS APP APP MACHINE x y BOT"
  IO.println "48. LESS APP MACHINE x APP MACHINE y |- LESS x y"
