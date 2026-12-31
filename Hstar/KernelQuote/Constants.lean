module

public import Hstar.KernelQuote.Expression

/-! # Constant headers, definitions, theorem bodies and inductive blocks -/

@[expose] public section
namespace Hstar.KernelQuote

def putSafety : Lean.DefinitionSafety → QuotedTree
  | .«unsafe» => .node (TreeCode.nat 0) .leaf
  | .safe => .node (TreeCode.nat 1) .leaf
  | .«partial» => .node (TreeCode.nat 2) .leaf

def readSafety : QuotedTree → Option Lean.DefinitionSafety
  | .leaf => none
  | .node t p =>
    match TreeCode.getNat t, p with
    | some 0, .leaf => some .«unsafe»
    | some 1, .leaf => some .safe
    | some 2, .leaf => some .«partial»
    | _, _ => none

theorem safety_back (x : Lean.DefinitionSafety) : readSafety (putSafety x) = some x := by
  cases x <;> simp [putSafety,readSafety,TreeCode.getNat_nat]

def safety : Codec Lean.DefinitionSafety := ⟨putSafety,readSafety,safety_back⟩

def putHints : Lean.ReducibilityHints → QuotedTree
  | .opaque => .node (TreeCode.nat 0) .leaf
  | .abbrev => .node (TreeCode.nat 1) .leaf
  | .regular a0 => .node (TreeCode.nat 2) (small.put a0)

def readHints : QuotedTree → Option Lean.ReducibilityHints
  | .leaf => none
  | .node t p =>
    match TreeCode.getNat t, p with
    | some 0, .leaf => some .opaque
    | some 1, .leaf => some .abbrev
    | some 2, a0 => do return .regular (← small.read a0)
    | _, _ => none

theorem hints_back (x : Lean.ReducibilityHints) : readHints (putHints x) = some x := by
  cases x <;> simp [putHints,readHints,TreeCode.getNat_nat,Codec.back]

def hints : Codec Lean.ReducibilityHints := ⟨putHints,readHints,hints_back⟩

def header : Codec Lean.ConstantVal :=
  (symbol.pair (symbol.list.pair expr)).via
    (fun ⟨a0, a1, a2⟩ => (a0, a1, a2))
    (fun (a0, a1, a2) => ⟨a0, a1, a2⟩) (by intro x; cases x; rfl)

def assumptionData : Codec Lean.AxiomVal :=
  (header.pair boolean).via
    (fun ⟨a0, a1⟩ => (a0, a1))
    (fun (a0, a1) => ⟨a0, a1⟩) (by intro x; cases x; rfl)

def definition : Codec Lean.DefinitionVal :=
  (header.pair (expr.pair (hints.pair (safety.pair symbol.list)))).via
    (fun ⟨a0, a1, a2, a3, a4⟩ => (a0, a1, a2, a3, a4))
    (fun (a0, a1, a2, a3, a4) => ⟨a0, a1, a2, a3, a4⟩) (by intro x; cases x; rfl)

def proofData : Codec Lean.TheoremVal :=
  (header.pair (expr.pair symbol.list)).via
    (fun ⟨a0, a1, a2⟩ => (a0, a1, a2))
    (fun (a0, a1, a2) => ⟨a0, a1, a2⟩) (by intro x; cases x; rfl)

def opaqueData : Codec Lean.OpaqueVal :=
  (header.pair (expr.pair (boolean.pair symbol.list))).via
    (fun ⟨a0, a1, a2, a3⟩ => (a0, a1, a2, a3))
    (fun (a0, a1, a2, a3) => ⟨a0, a1, a2, a3⟩) (by intro x; cases x; rfl)

def constructor : Codec Lean.Constructor :=
  (symbol.pair expr).via
    (fun ⟨a0, a1⟩ => (a0, a1))
    (fun (a0, a1) => ⟨a0, a1⟩) (by intro x; cases x; rfl)

def inductiveType : Codec Lean.InductiveType :=
  (symbol.pair (expr.pair constructor.list)).via
    (fun ⟨a0, a1, a2⟩ => (a0, a1, a2))
    (fun (a0, a1, a2) => ⟨a0, a1, a2⟩) (by intro x; cases x; rfl)

end Hstar.KernelQuote
