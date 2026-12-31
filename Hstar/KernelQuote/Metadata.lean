module

public import Hstar.KernelQuote.Sources

/-! # Nested syntax and every expression metadata value -/

@[expose] public section
namespace Hstar.KernelQuote

mutual

def putSyntax : Lean.Syntax → QuotedTree
  | .missing => .leaf
  | .node i k ⟨xs⟩ => .node .leaf (.node (source.put i) (.node (symbol.put k) (putArgs xs)))
  | .atom i v => .node (TreeCode.nat 1) (.node (source.put i) (text.put v))
  | .ident i r v p => .node (TreeCode.nat 2) (.node (source.put i)
      (.node (fragment.put r) (.node (symbol.put v) (resolved.list.put p))))

def putArgs : List Lean.Syntax → QuotedTree
  | [] => .leaf
  | x :: xs => .node (putSyntax x) (putArgs xs)

end

mutual

def readSyntax : QuotedTree → Option Lean.Syntax
  | .leaf => some .missing
  | .node .leaf (.node i (.node k xs)) => do
      return .node (← source.read i) (← symbol.read k) ⟨← readArgs xs⟩
  | .node t p =>
    match TreeCode.getNat t, p with
    | some 1, .node i v => do return .atom (← source.read i) (← text.read v)
    | some 2, .node i (.node r (.node v ps)) => do
        return .ident (← source.read i) (← fragment.read r) (← symbol.read v) (← resolved.list.read ps)
    | _, _ => none

def readArgs : QuotedTree → Option (List Lean.Syntax)
  | .leaf => some []
  | .node x xs => do return (← readSyntax x) :: (← readArgs xs)

end

theorem syntax_back (x : Lean.Syntax) : readSyntax (putSyntax x) = some x := by
  induction x using Lean.Syntax.rec
    (motive_2 := fun xs => readArgs (putArgs xs.toList) = some xs.toList)
    (motive_3 := fun xs => readArgs (putArgs xs) = some xs) with
  | node i k xs ih =>
    cases xs with
    | mk ys =>
      change readArgs (putArgs ys) = some ys at ih
      simp [putSyntax,readSyntax,Codec.back,ih]
  | atom | ident => simp [putSyntax,readSyntax,TreeCode.nat,TreeCode.getNat,Codec.back]
  | missing | nil => rfl
  | mk _ ih => exact ih
  | cons _ _ i j => simp [putArgs,readArgs,i,j]

def syntaxTree : Codec Lean.Syntax := ⟨putSyntax,readSyntax,syntax_back⟩

def putDatum : Lean.DataValue → QuotedTree
  | .ofString a0 => .node (TreeCode.nat 0) (text.put a0)
  | .ofBool a0 => .node (TreeCode.nat 1) (boolean.put a0)
  | .ofName a0 => .node (TreeCode.nat 2) (symbol.put a0)
  | .ofNat a0 => .node (TreeCode.nat 3) (natural.put a0)
  | .ofInt a0 => .node (TreeCode.nat 4) (integer.put a0)
  | .ofSyntax a0 => .node (TreeCode.nat 5) (syntaxTree.put a0)

def readDatum : QuotedTree → Option Lean.DataValue
  | .leaf => none
  | .node t p =>
    match TreeCode.getNat t, p with
    | some 0, a0 => do return .ofString (← text.read a0)
    | some 1, a0 => do return .ofBool (← boolean.read a0)
    | some 2, a0 => do return .ofName (← symbol.read a0)
    | some 3, a0 => do return .ofNat (← natural.read a0)
    | some 4, a0 => do return .ofInt (← integer.read a0)
    | some 5, a0 => do return .ofSyntax (← syntaxTree.read a0)
    | _, _ => none

theorem datum_back (x : Lean.DataValue) : readDatum (putDatum x) = some x := by
  cases x <;> simp [putDatum,readDatum,TreeCode.getNat_nat,Codec.back]

def datum : Codec Lean.DataValue := ⟨putDatum,readDatum,datum_back⟩

def metadata : Codec Lean.KVMap :=
  (symbol.pair datum).list.via Lean.KVMap.entries Lean.KVMap.mk (fun _ => rfl)

end Hstar.KernelQuote
