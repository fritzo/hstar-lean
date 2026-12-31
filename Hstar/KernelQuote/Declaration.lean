module

public import Hstar.KernelQuote.Constants

/-! # All kernel declarations and ordered declaration sequences -/

@[expose] public section
namespace Hstar.KernelQuote

def putDeclaration : Lean.Declaration → QuotedTree
  | .axiomDecl a0 => .node (TreeCode.nat 0) (assumptionData.put a0)
  | .defnDecl a0 => .node (TreeCode.nat 1) (definition.put a0)
  | .thmDecl a0 => .node (TreeCode.nat 2) (proofData.put a0)
  | .opaqueDecl a0 => .node (TreeCode.nat 3) (opaqueData.put a0)
  | .quotDecl => .node (TreeCode.nat 4) .leaf
  | .mutualDefnDecl a0 => .node (TreeCode.nat 5) (definition.list.put a0)
  | .inductDecl a0 a1 a2 a3 => .node (TreeCode.nat 6) (.node (symbol.list.put a0) (.node (natural.put a1) (.node (inductiveType.list.put a2) (boolean.put a3))))

def readDeclaration : QuotedTree → Option Lean.Declaration
  | .leaf => none
  | .node t p =>
    match TreeCode.getNat t, p with
    | some 0, a0 => do return .axiomDecl (← assumptionData.read a0)
    | some 1, a0 => do return .defnDecl (← definition.read a0)
    | some 2, a0 => do return .thmDecl (← proofData.read a0)
    | some 3, a0 => do return .opaqueDecl (← opaqueData.read a0)
    | some 4, .leaf => some .quotDecl
    | some 5, a0 => do return .mutualDefnDecl (← definition.list.read a0)
    | some 6, (.node a0 (.node a1 (.node a2 a3))) => do return .inductDecl (← symbol.list.read a0) (← natural.read a1) (← inductiveType.list.read a2) (← boolean.read a3)
    | _, _ => none

theorem declaration_back (x : Lean.Declaration) : readDeclaration (putDeclaration x) = some x := by
  cases x <;> simp [putDeclaration,readDeclaration,TreeCode.getNat_nat,Codec.back]

def declaration : Codec Lean.Declaration := ⟨putDeclaration,readDeclaration,declaration_back⟩

def commands := declaration.list

theorem commands_roundtrip (ds : List Lean.Declaration) :
    commands.decode (commands.term ds) = some ds := commands.roundtrip ds

theorem commands_exact (t : Term) (ds : List Lean.Declaration) :
    commands.decode t = some ds ↔ commands.term ds = t := commands.decode_iff t ds

end Hstar.KernelQuote
