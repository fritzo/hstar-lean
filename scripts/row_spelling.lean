import Hstar.Oracle.WorkRows
import Hstar.Oracle.GraphTerms
import Hstar.Oracle.IndexedTransfer
import Hstar.Oracle.StageExport
import Hstar.Oracle.CompactSelection
import Hstar.Oracle.AppliedCover
import Hstar.Oracle.AppliedCofinal
import Hstar.Oracle.AppliedPower

/-!
Count applications in the actual ground proof payloads. Each application
is interned by its ordered pair of child identifiers. The first count
includes repeated occurrences, the second counts distinct applications.
Run with lake env lean scripts/row_spelling.lean.
-/

open Hstar Hstar.Membership Hstar.Observation.Completion.Reflection

def payload (t : List Sentence) : Term :=
  Flat.Annihilator.Literal.target Delta.alphabet (founded t).encode

example (t : List Sentence) : Work.target (founded t) = Work.Claim.yes .proof (payload t) := rfl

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

#eval stats [payload Classes.relational]
#eval stats [payload Rows.theory]

#eval stats [Formal.push Flat.Spell.top (Direct.existsModel Rows.theory)]

open Hstar.Observation.Completion.Reflection.FirstOrder
#eval stats [Formal.push Flat.Spell.top Indexed.premise.term]

#eval stats [Formal.push Flat.Spell.top Indexed.Clock.premise.term]
#eval stats [Formal.push Flat.Spell.top Indexed.Clock.premise.term,
  Formal.push Flat.Spell.top Indexed.Clock.base.term]

#eval stats [Formal.push Flat.Spell.top Indexed.Selection.premise.term]
#eval stats [Formal.push Flat.Spell.top Indexed.Selection.withStages.term]

#eval stats [Formal.push Flat.Spell.top (Key.pack Fin.elim0 Indexed.Selection.premise)]
#eval stats [Formal.push Flat.Spell.top (Key.pack Fin.elim0 Indexed.Selection.withStages)]

#eval stats [Formal.push Flat.Spell.top Applying.premise.term]
#eval stats [Formal.push Flat.Spell.top (Key.term Applying.premise)]
#eval stats [Formal.push Flat.Spell.top (Key.term Applying.Recursion.premise)]

open Hstar.Membership.Hierarchy
#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Stronger.premise (tower 1)))]
#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Stronger.premise (tower 2)))]
#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Stronger.premise (tower 3)))]

#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Stronger.premise (chain 1)))]
#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Stronger.premise (chain 2)))]
#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Stronger.premise (chain 3)))]
#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Stronger.premise (chain 4)))]
#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Stronger.premise (chain 8)))]

#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Local.premise 1))]
#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Local.premise 2))]
#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Local.premise 3))]
#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Local.premise 4))]
#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Local.premise 8))]

-- Scales.premise takes the number of edges between levels.
#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Scales.premise 0))]
#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Scales.premise 1))]
#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Scales.premise 2))]
#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Scales.premise 3))]
#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Scales.premise 7))]

#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Stronger.premise cofinal))]
#eval stats [Formal.push Flat.Spell.top (Key.term Applying.Cofinal.premise)]
#eval stats [Formal.push Flat.Spell.top (Key.term Applying.Cofinal.premise),
  Formal.push Flat.Spell.top (Key.term Applying.Cofinal.properClass)]

#eval stats [Formal.push Flat.Spell.top (Key.term (Applying.Scales.premise 1)),
  Formal.push Flat.Spell.top (Key.term (Applying.Scales.powerClaim 1))]
