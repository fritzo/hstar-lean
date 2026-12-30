import Hstar.Oracle.WorkPortfolio
import Hstar.Oracle.WorkReplayNative
import Hstar.Oracle.WorkReplayCenter
import Hstar.Oracle.WorkReplayMasks
import Hstar.Oracle.WorkReplayRequest
import Hstar.Oracle.WorkReplayCallback
import Std.Data.HashMap

/-!
Display the candidate clauses or concrete traces. The default output is
itself Lean code with a universally quantified identity per block.
Run the generated source through Lean to check the rendering.
-/

open Hstar Hstar.Observation.Completion Hstar.Observation.Completion.Reflection Work

def names : List (String × String × Term) :=
  [("DETECT","Support.detector",Support.detector),
   ("SHORTB","Audit.Short.blue",Audit.Short.blue),
   ("SHORTC","Audit.Short.flip",Audit.Short.flip),
   ("S","Term.s",Term.s),
   ("K","Term.k",Term.k),
   ("J","Term.j",Term.j),
   ("B","Term.b",Term.b),
   ("I","Term.identity",Term.identity),
   ("C","Term.c",Term.c),
   ("W","Term.w",Term.w),
   ("BOT","Term.bottom",Term.bottom),
   ("TOP","Term.top",Term.top),
   ("Y","Term.leastFixedPoint",Term.leastFixedPoint),
   ("V","Term.closure",Term.closure),
   ("DIV","Term.div",Term.div),
   ("PAIR","Term.pair",Term.pair),
   ("HD","Formal.first",Formal.first),
   ("TL","Formal.second",Formal.second),
   ("UNC","Reflection.Finite.unc",Reflection.Finite.unc),
   ("TRUE","Flat.Spell.top",Flat.Spell.top),
   ("FALSE","Work.absurd",Work.absurd),
   ("DATA","Flat.Spell.guard Loop.Ground.scott Power.Base.num",Flat.Spell.guard Loop.Ground.scott .num),
   ("CALL","Fusion.callback",Fusion.callback),
   ("REQUEST","Alias.request",Alias.request),
   ("SUBST","Alias.substitution",Alias.substitution),
   ("PRE","Alias.premise false",Alias.premise false),
   ("POST","Alias.result false",Alias.result false),
   ("PRE_REV","Alias.premise true",Alias.premise true),
   ("POST_REV","Alias.result true",Alias.result true),
   ("HIT","Cover.key",Cover.key),
   ("SPEC","Cover.spec",Cover.spec),
   ("LOW","Cover.low",Cover.low),
   ("HIGH","Cover.high",Cover.high),
   ("MASK","Fusion.maskTerm",Fusion.maskTerm),
   ("HULL","Samples.Deflation.hullTerm",Samples.Deflation.hullTerm),
   ("PAD","Samples.Deflation.padTerm",Samples.Deflation.padTerm),
   ("L","Saturate.l",Saturate.l),
   ("R","Saturate.r",Saturate.r),
   ("F","Center.canonicalize",Center.canonicalize),
   ("E","MaskStream.floorTerm",MaskStream.floorTerm),
   ("U","MaskStream.allTerm",MaskStream.allTerm),
   ("ATOM","MaskStream.zero",MaskStream.zero),
   ("PUT","MaskStream.putR",MaskStream.putR),
   ("READ","MaskStream.readR",MaskStream.readR)]

def sections : List (String × String × Bundle) :=
  [("background","Alias.background",Alias.background),
   ("reference","(core false).drop 9",(core false).drop 9),
   ("direct","(Direct.theory false Direct.plain).drop 9",(Direct.theory false Direct.plain).drop 9),
   ("named","(Direct.theory false (Direct.small false)).drop 9",(Direct.theory false (Direct.small false)).drop 9),
   ("cover","(Cover.theory false false).drop 9",(Cover.theory false false).drop 9),
   ("projected","((Direct.theory true Direct.plain).drop 13).take 2",((Direct.theory true Direct.plain).drop 13).take 2),
   ("cancellation","Cancel.supplement",Cancel.supplement),
   ("outer","Menu.outer.rules",Menu.outer.rules),
   ("exports","Menu.exports.rules",Menu.exports.rules),
   ("outputs","Menu.outputs.rules",Menu.outputs.rules),
   ("detector","Menu.detector.rules",Menu.detector.rules),
   ("iteration","Menu.iteration.rules",Menu.iteration.rules),
   ("post","Menu.post.rules",Menu.post.rules),
   ("signs","Menu.signs.rules",Menu.signs.rules),
   ("compare","Menu.compare.rules",Menu.compare.rules),
   ("factor","Menu.factor.rules",Menu.factor.rules),
   ("collect","Menu.collect.rules",Menu.collect.rules),
   ("witnesses","Menu.witnesses.rules",Menu.witnesses.rules),
   ("bounds","Menu.bounds.rules",Menu.bounds.rules),
   ("action","Menu.action.rules",Menu.action.rules),
   ("split","Menu.split.rules",Menu.split.rules),
   ("forms","Menu.forms.rules",Menu.forms.rules),
   ("shape","Menu.shape.rules",Menu.shape.rules),
   ("theorems","Menu.theorems.rules",Menu.theorems.rules),
   ("andRules","Menu.andRules.rules",Menu.andRules.rules),
   ("implication","Menu.implication.rules",Menu.implication.rules),
   ("validKeys","Menu.validKeys.rules",Menu.validKeys.rules),
   ("backwards","Menu.backwards.rules",Menu.backwards.rules),
   ("valid","Menu.valid.rules",Menu.valid.rules),
   ("invalid","Menu.invalid.rules",Menu.invalid.rules),
   ("equal","Menu.equal.rules",Menu.equal.rules),
   ("order","Menu.order.rules",Menu.order.rules),
   ("negative","Menu.negative.rules",Menu.negative.rules),
   ("constants","Menu.constants.rules",Menu.constants.rules),
   ("zero","Menu.zero.rules",Menu.zero.rules),
   ("nonzero","Menu.nonzero.rules",Menu.nonzero.rules),
   ("strict","Menu.strict.rules",Menu.strict.rules),
   ("dichotomy","Menu.dichotomy.rules",Menu.dichotomy.rules),
   ("dataEq","Menu.dataEq.rules",Menu.dataEq.rules),
   ("dataLe","Menu.dataLe.rules",Menu.dataLe.rules),
   ("dataNle","Menu.dataNle.rules",Menu.dataNle.rules),
   ("requests","Menu.requests.rules",Menu.requests.rules),
   ("closures","Menu.closures.rules",Menu.closures.rules),
   ("recursion","Menu.recursion.rules",Menu.recursion.rules),
   ("tests","Menu.tests.rules",Menu.tests.rules),
   ("interval","Menu.interval.rules",Menu.interval.rules),
   ("unique","Menu.unique.rules",Menu.unique.rules),
   ("notUnique","Menu.notUnique.rules",Menu.notUnique.rules),
   ("fixProof","Menu.fixProof.rules",Menu.fixProof.rules),
   ("transport","Menu.transport.rules",Menu.transport.rules),
   ("deflations","Menu.deflations.rules",Menu.deflations.rules),
   ("scopes","Menu.scopes.rules",Menu.scopes.rules),
   ("callbacks","Menu.callbacks.rules",Menu.callbacks.rules),
   ("mask","Menu.mask.rules",Menu.mask.rules),
   ("maskStrict","Menu.maskStrict.rules",Menu.maskStrict.rules),
   ("maskUnique","Menu.maskUnique.rules",Menu.maskUnique.rules),
   ("maskOrder","Menu.maskOrder.rules",Menu.maskOrder.rules),
   ("maskFail","Menu.maskFail.rules",Menu.maskFail.rules),
   ("conditional","Menu.conditional.rules",Menu.conditional.rules),
   ("products","Menu.products.rules",Menu.products.rules),
   ("live","Menu.live.rules",Menu.live.rules),
   ("endpoints","Menu.endpoints.rules",Menu.endpoints.rules),
   ("normal","Menu.normal.rules",Menu.normal.rules),
   ("complements","Menu.complements.rules",Menu.complements.rules),
   ("access","Menu.access.rules",Menu.access.rules),
   ("maskFusion","Menu.maskFusion.rules",Menu.maskFusion.rules),
   ("inductionKeys","(Menu.inductionKeys false).rules",(Menu.inductionKeys false).rules),
   ("reverseKeys","(Menu.inductionKeys true).rules",(Menu.inductionKeys true).rules),
   ("expansion","(Menu.expansion false).rules",(Menu.expansion false).rules),
   ("reverseExpansion","(Menu.expansion true).rules",(Menu.expansion true).rules)]

def demos : List (String × String × Replay.Test) :=
  [("nativeFailure","Replay.nativeFailure",Replay.nativeFailure),
   ("nativeCollapse","Replay.nativeCollapse",Replay.nativeCollapse),
   ("exportKey","Replay.exportKey",Replay.exportKey),
   ("exportCover","Replay.exportCover",Replay.exportCover),
   ("directCallback","Replay.directCallback",Replay.directCallback),
   ("expandedCallback","Replay.expandedCallback",Replay.expandedCallback),
   ("guardedFailure","Replay.guardedFailure",Replay.guardedFailure),
   ("negativeMask","Replay.negativeMask",Replay.negativeMask),
   ("positiveMask","Replay.positiveMask",Replay.positiveMask),
   ("collapseMask","Replay.collapseMask",Replay.collapseMask),
   ("emptyBit","Replay.emptyBit",Replay.emptyBit),
   ("fullBit","Replay.fullBit",Replay.fullBit),
   ("named","Replay.named",Replay.named),
   ("expanded","Replay.expanded",Replay.expanded)]

/-- Propose a rendering by recognizing three stand-ins. The generated
identities quantify over arbitrary assignments, so a collision or a
dependency on a fourth variable must also pass definitional equality. -/
def marker (i : Nat) : Term := .app (.app .j .j) ((i+6).repeat (Term.app .j) .k)

def short (t : Term) : Option String := Id.run do
  for i in [:3] do
    if t == marker i then return some s!"_x{i}"
  for (k,_,v) in names do
    if t == v then return some k
  return none

def spell (t : Term) : String :=
  match short t with
  | some k => k
  | none =>
    match t with
    | .app f x =>
      let other (_ : Unit) := "(" ++ spell f ++ " ▹ " ++ spell x ++ ")"
      if let .app g a := f then
        if g == Term.b then "(Term.comp " ++ spell a ++ " " ++ spell x ++ ")"
        else if g == Term.j then "(Term.join " ++ spell a ++ " " ++ spell x ++ ")"
        else if let .app h u := a then
          if g == Term.s && h == .app .b .pair then
            "(Formal.push " ++ spell u ++ " " ++ spell x ++ ")"
          else other ()
        else other ()
      else other ()
    | _ => "unknown"

def tag : Tag → String
  | .proof => ".proof"
  | .valid => ".valid"
  | .form => ".form"
  | .unique => ".unique"
  | .strict => ".strict"
  | .closure => ".closure"

def claim : Claim → String
  | .eq x y => s!".eq {spell x} {spell y}"
  | .le x y => s!".le {spell x} {spell y}"
  | .nle x y => s!".nle {spell x} {spell y}"
  | .yes k x => s!".yes {tag k} {spell x}"
  | .no k x => s!".no {tag k} {spell x}"

def claims (ps : List Claim) := "[" ++ String.intercalate ", " (ps.map claim) ++ "]"

def rule (r : Rule) := "⟨" ++ claims r.inputs ++ ", " ++ claim r.output ++ "⟩"

def prelude : IO Unit := do
  IO.println "import Hstar.Oracle.WorkPortfolio"
  for k in ["Center", "Masks", "Request", "Callback", "Native"] do
    IO.println ("import Hstar.Oracle.WorkReplay" ++ k)
  IO.println "open Hstar Hstar.Observation.Completion Hstar.Observation.Completion.Reflection Work"
  IO.println "noncomputable section"
  IO.println "local infixl:70 \" ▹ \" => Term.app"
  for (k,source,_) in names do
    IO.println s!"local notation \"{k}\" => ({source})"

def table : IO Unit := do
  prelude
  for (k,source,rs) in sections do
    IO.println s!"\n-- {k} ({rs.length})"
    let (xs,args) := if k == "background" then ("_x0 _x1 _x2","(σ 0) (σ 1) (σ 2)")
      else ("_x0 _x1","(σ 0) (σ 1)")
    IO.println s!"def rows_{k} ({xs} : Term) : List Rule :="
    IO.println ("  [" ++ String.intercalate ",\n   " (rs.map fun f => rule (f marker)) ++ "]")
    IO.println s!"example (σ : ℕ → Term) : ({source}).map (· σ) = rows_{k} {args} := rfl"
  for src in ["core false", "Direct.theory false Direct.plain",
      "Direct.theory false (Direct.small false)", "Cover.theory false false"] do
    IO.println s!"example : {src} = Alias.background ++ ({src}).drop 9 := rfl"

def traces : IO Unit := do
  prelude
  for (k,source,test) in demos do
    IO.println s!"\n-- {k}"
    IO.println s!"example : {source}.known = {claims test.known} := rfl"
    IO.println s!"example : {source}.trace.map Replay.Step.rule ="
    IO.println ("  [" ++ String.intercalate ",\n   " (test.trace.map fun a => rule a.rule) ++ "] := rfl")
    IO.println s!"example : {source}.goal = {claim test.goal} := rfl"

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

def definitions : IO Unit := do
  prelude
  let (roots, g) := (names.mapM fun k => intern k.2.2).run {}
  for (l,r) in g.entries, i in [:g.entries.size] do
    IO.println s!"def {node (i+3)} := {node l} ▹ {node r}"
  for k in names, r in roots do
    IO.println s!"example : {k.1} = {node r} := rfl"

def main : List String → IO Unit
  | [] => table
  | ["definitions"] => definitions
  | ["traces"] => traces
  | _ => throw (IO.userError "Expected no arguments, definitions, or traces.")
