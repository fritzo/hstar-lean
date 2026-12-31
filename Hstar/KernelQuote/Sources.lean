module

public import Hstar.KernelQuote.Names

/-! # Preserve source positions and hygienic pre-resolution in syntax metadata -/

@[expose] public section
namespace Hstar.KernelQuote

def fragment : Codec Substring.Raw :=
  (text.pair (position.pair position)).via
    (fun ⟨a0, a1, a2⟩ => (a0, a1, a2))
    (fun (a0, a1, a2) => ⟨a0, a1, a2⟩) (by intro x; cases x; rfl)

def putSource : Lean.SourceInfo → QuotedTree
  | .none => .node (TreeCode.nat 0) .leaf
  | .synthetic a0 a1 a2 => .node (TreeCode.nat 1) (.node (position.put a0) (.node (position.put a1) (boolean.put a2)))
  | .original a0 a1 a2 a3 => .node (TreeCode.nat 2) (.node (fragment.put a0) (.node (position.put a1) (.node (fragment.put a2) (position.put a3))))

def readSource : QuotedTree → Option Lean.SourceInfo
  | .leaf => none
  | .node t p =>
    match TreeCode.getNat t, p with
    | some 0, .leaf => some .none
    | some 1, (.node a0 (.node a1 a2)) => do return .synthetic (← position.read a0) (← position.read a1) (← boolean.read a2)
    | some 2, (.node a0 (.node a1 (.node a2 a3))) => do return .original (← fragment.read a0) (← position.read a1) (← fragment.read a2) (← position.read a3)
    | _, _ => none

theorem source_back (x : Lean.SourceInfo) : readSource (putSource x) = some x := by
  cases x <;> simp [putSource,readSource,TreeCode.getNat_nat,Codec.back]

def source : Codec Lean.SourceInfo := ⟨putSource,readSource,source_back⟩

def putResolved : Lean.Syntax.Preresolved → QuotedTree
  | .namespace a0 => .node (TreeCode.nat 0) (symbol.put a0)
  | .decl a0 a1 => .node (TreeCode.nat 1) (.node (symbol.put a0) (text.list.put a1))

def readResolved : QuotedTree → Option Lean.Syntax.Preresolved
  | .leaf => none
  | .node t p =>
    match TreeCode.getNat t, p with
    | some 0, a0 => do return .namespace (← symbol.read a0)
    | some 1, (.node a0 a1) => do return .decl (← symbol.read a0) (← text.list.read a1)
    | _, _ => none

theorem resolved_back (x : Lean.Syntax.Preresolved) : readResolved (putResolved x) = some x := by
  cases x <;> simp [putResolved,readResolved,TreeCode.getNat_nat,Codec.back]

def resolved : Codec Lean.Syntax.Preresolved := ⟨putResolved,readResolved,resolved_back⟩

end Hstar.KernelQuote
