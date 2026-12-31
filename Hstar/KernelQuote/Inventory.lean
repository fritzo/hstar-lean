module

public import Hstar.KernelQuote.Constants

/-! # All stored constant variants, including generated eliminators -/

@[expose] public section
namespace Hstar.KernelQuote

def putQuotientKind : Lean.QuotKind → QuotedTree
  | .type => .node (TreeCode.nat 0) .leaf
  | .ctor => .node (TreeCode.nat 1) .leaf
  | .lift => .node (TreeCode.nat 2) .leaf
  | .ind => .node (TreeCode.nat 3) .leaf

def readQuotientKind : QuotedTree → Option Lean.QuotKind
  | .leaf => none
  | .node t p =>
    match TreeCode.getNat t, p with
    | some 0, .leaf => some .type
    | some 1, .leaf => some .ctor
    | some 2, .leaf => some .lift
    | some 3, .leaf => some .ind
    | _, _ => none

theorem quotientKind_back (x : Lean.QuotKind) : readQuotientKind (putQuotientKind x) = some x := by
  cases x <;> simp [putQuotientKind,readQuotientKind,TreeCode.getNat_nat]

def quotientKind : Codec Lean.QuotKind := ⟨putQuotientKind,readQuotientKind,quotientKind_back⟩

def quotient : Codec Lean.QuotVal :=
  (header.pair quotientKind).via
    (fun ⟨a0, a1⟩ => (a0, a1))
    (fun (a0, a1) => ⟨a0, a1⟩) (by intro x; cases x; rfl)

def inductiveData : Codec Lean.InductiveVal :=
  (header.pair (natural.pair (natural.pair (symbol.list.pair (symbol.list.pair (natural.pair (boolean.pair (boolean.pair boolean)))))))).via
    (fun ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ => (a0, a1, a2, a3, a4, a5, a6, a7, a8))
    (fun (a0, a1, a2, a3, a4, a5, a6, a7, a8) => ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩) (by intro x; cases x; rfl)

def constructorData : Codec Lean.ConstructorVal :=
  (header.pair (symbol.pair (natural.pair (natural.pair (natural.pair boolean))))).via
    (fun ⟨a0, a1, a2, a3, a4, a5⟩ => (a0, a1, a2, a3, a4, a5))
    (fun (a0, a1, a2, a3, a4, a5) => ⟨a0, a1, a2, a3, a4, a5⟩) (by intro x; cases x; rfl)

def rule : Codec Lean.RecursorRule :=
  (symbol.pair (natural.pair expr)).via
    (fun ⟨a0, a1, a2⟩ => (a0, a1, a2))
    (fun (a0, a1, a2) => ⟨a0, a1, a2⟩) (by intro x; cases x; rfl)

def recursor : Codec Lean.RecursorVal :=
  (header.pair (symbol.list.pair (natural.pair (natural.pair (natural.pair (natural.pair (rule.list.pair (boolean.pair boolean)))))))).via
    (fun ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ => (a0, a1, a2, a3, a4, a5, a6, a7, a8))
    (fun (a0, a1, a2, a3, a4, a5, a6, a7, a8) => ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩) (by intro x; cases x; rfl)

def putConstant : Lean.ConstantInfo → QuotedTree
  | .axiomInfo a0 => .node (TreeCode.nat 0) (assumptionData.put a0)
  | .defnInfo a0 => .node (TreeCode.nat 1) (definition.put a0)
  | .thmInfo a0 => .node (TreeCode.nat 2) (proofData.put a0)
  | .opaqueInfo a0 => .node (TreeCode.nat 3) (opaqueData.put a0)
  | .quotInfo a0 => .node (TreeCode.nat 4) (quotient.put a0)
  | .inductInfo a0 => .node (TreeCode.nat 5) (inductiveData.put a0)
  | .ctorInfo a0 => .node (TreeCode.nat 6) (constructorData.put a0)
  | .recInfo a0 => .node (TreeCode.nat 7) (recursor.put a0)

def readConstant : QuotedTree → Option Lean.ConstantInfo
  | .leaf => none
  | .node t p =>
    match TreeCode.getNat t, p with
    | some 0, a0 => do return .axiomInfo (← assumptionData.read a0)
    | some 1, a0 => do return .defnInfo (← definition.read a0)
    | some 2, a0 => do return .thmInfo (← proofData.read a0)
    | some 3, a0 => do return .opaqueInfo (← opaqueData.read a0)
    | some 4, a0 => do return .quotInfo (← quotient.read a0)
    | some 5, a0 => do return .inductInfo (← inductiveData.read a0)
    | some 6, a0 => do return .ctorInfo (← constructorData.read a0)
    | some 7, a0 => do return .recInfo (← recursor.read a0)
    | _, _ => none

theorem constant_back (x : Lean.ConstantInfo) : readConstant (putConstant x) = some x := by
  cases x <;> simp [putConstant,readConstant,TreeCode.getNat_nat,Codec.back]

def constant : Codec Lean.ConstantInfo := ⟨putConstant,readConstant,constant_back⟩

/-- A snapshot is data, not an instruction to trust these entries. -/
def inventory := constant.list

theorem inventory_roundtrip (xs : List Lean.ConstantInfo) :
    inventory.decode (inventory.term xs) = some xs := inventory.roundtrip xs

end Hstar.KernelQuote
