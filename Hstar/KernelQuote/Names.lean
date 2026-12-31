module

public import Hstar.KernelQuote.Scalars

/-! # Hierarchical names and all universe level constructors -/

@[expose] public section
namespace Hstar.KernelQuote

def putSymbol : Lean.Name → QuotedTree
  | .anonymous => .node (TreeCode.nat 0) .leaf
  | .str a0 a1 => .node (TreeCode.nat 1) (.node (putSymbol a0) (text.put a1))
  | .num a0 a1 => .node (TreeCode.nat 2) (.node (putSymbol a0) (natural.put a1))

def readSymbol : QuotedTree → Option Lean.Name
  | .leaf => none
  | .node t p =>
    match TreeCode.getNat t, p with
    | some 0, .leaf => some .anonymous
    | some 1, (.node a0 a1) => do return .str (← readSymbol a0) (← text.read a1)
    | some 2, (.node a0 a1) => do return .num (← readSymbol a0) (← natural.read a1)
    | _, _ => none

theorem symbol_back (x : Lean.Name) : readSymbol (putSymbol x) = some x := by
  induction x <;> simp [putSymbol,readSymbol,TreeCode.getNat_nat,Codec.back, *]

def symbol : Codec Lean.Name := ⟨putSymbol,readSymbol,symbol_back⟩

def levelId : Codec Lean.LMVarId :=
  symbol.via Lean.LevelMVarId.name Lean.LevelMVarId.mk (fun _ => rfl)

def putLevel : Lean.Level → QuotedTree
  | .zero => .node (TreeCode.nat 0) .leaf
  | .succ a0 => .node (TreeCode.nat 1) (putLevel a0)
  | .max a0 a1 => .node (TreeCode.nat 2) (.node (putLevel a0) (putLevel a1))
  | .imax a0 a1 => .node (TreeCode.nat 3) (.node (putLevel a0) (putLevel a1))
  | .param a0 => .node (TreeCode.nat 4) (symbol.put a0)
  | .mvar a0 => .node (TreeCode.nat 5) (levelId.put a0)

def readLevel : QuotedTree → Option Lean.Level
  | .leaf => none
  | .node t p =>
    match TreeCode.getNat t, p with
    | some 0, .leaf => some .zero
    | some 1, a0 => do return .succ (← readLevel a0)
    | some 2, (.node a0 a1) => do return .max (← readLevel a0) (← readLevel a1)
    | some 3, (.node a0 a1) => do return .imax (← readLevel a0) (← readLevel a1)
    | some 4, a0 => do return .param (← symbol.read a0)
    | some 5, a0 => do return .mvar (← levelId.read a0)
    | _, _ => none

theorem level_back (x : Lean.Level) : readLevel (putLevel x) = some x := by
  induction x <;> simp [putLevel,readLevel,TreeCode.getNat_nat,Codec.back, *]

def level : Codec Lean.Level := ⟨putLevel,readLevel,level_back⟩

end Hstar.KernelQuote
