module

public import Hstar.KernelQuote.Metadata

/-! # Lossless serialization of all Lean expressions, including metavariables -/

@[expose] public section
namespace Hstar.KernelQuote

def putBinder : Lean.BinderInfo → QuotedTree
  | .default => .node (TreeCode.nat 0) .leaf
  | .implicit => .node (TreeCode.nat 1) .leaf
  | .strictImplicit => .node (TreeCode.nat 2) .leaf
  | .instImplicit => .node (TreeCode.nat 3) .leaf

def readBinder : QuotedTree → Option Lean.BinderInfo
  | .leaf => none
  | .node t p =>
    match TreeCode.getNat t, p with
    | some 0, .leaf => some .default
    | some 1, .leaf => some .implicit
    | some 2, .leaf => some .strictImplicit
    | some 3, .leaf => some .instImplicit
    | _, _ => none

theorem binder_back (x : Lean.BinderInfo) : readBinder (putBinder x) = some x := by
  cases x <;> simp [putBinder,readBinder,TreeCode.getNat_nat]

def binder : Codec Lean.BinderInfo := ⟨putBinder,readBinder,binder_back⟩

def putLiteral : Lean.Literal → QuotedTree
  | .natVal a0 => .node (TreeCode.nat 0) (natural.put a0)
  | .strVal a0 => .node (TreeCode.nat 1) (text.put a0)

def readLiteral : QuotedTree → Option Lean.Literal
  | .leaf => none
  | .node t p =>
    match TreeCode.getNat t, p with
    | some 0, a0 => do return .natVal (← natural.read a0)
    | some 1, a0 => do return .strVal (← text.read a0)
    | _, _ => none

theorem literal_back (x : Lean.Literal) : readLiteral (putLiteral x) = some x := by
  cases x <;> simp [putLiteral,readLiteral,TreeCode.getNat_nat,Codec.back]

def literal : Codec Lean.Literal := ⟨putLiteral,readLiteral,literal_back⟩

def freeId : Codec Lean.FVarId := symbol.via Lean.FVarId.name Lean.FVarId.mk (fun _ => rfl)

def metaId : Codec Lean.MVarId := symbol.via Lean.MVarId.name Lean.MVarId.mk (fun _ => rfl)

def putExpr : Lean.Expr → QuotedTree
  | .bvar a0 => .node (TreeCode.nat 0) (natural.put a0)
  | .fvar a0 => .node (TreeCode.nat 1) (freeId.put a0)
  | .mvar a0 => .node (TreeCode.nat 2) (metaId.put a0)
  | .sort a0 => .node (TreeCode.nat 3) (level.put a0)
  | .const a0 a1 => .node (TreeCode.nat 4) (.node (symbol.put a0) (level.list.put a1))
  | .app a0 a1 => .node (TreeCode.nat 5) (.node (putExpr a0) (putExpr a1))
  | .lam a0 a1 a2 a3 => .node (TreeCode.nat 6) (.node (symbol.put a0) (.node (putExpr a1) (.node (putExpr a2) (binder.put a3))))
  | .forallE a0 a1 a2 a3 => .node (TreeCode.nat 7) (.node (symbol.put a0) (.node (putExpr a1) (.node (putExpr a2) (binder.put a3))))
  | .letE a0 a1 a2 a3 a4 => .node (TreeCode.nat 8) (.node (symbol.put a0) (.node (putExpr a1) (.node (putExpr a2) (.node (putExpr a3) (boolean.put a4)))))
  | .lit a0 => .node (TreeCode.nat 9) (literal.put a0)
  | .mdata a0 a1 => .node (TreeCode.nat 10) (.node (metadata.put a0) (putExpr a1))
  | .proj a0 a1 a2 => .node (TreeCode.nat 11) (.node (symbol.put a0) (.node (natural.put a1) (putExpr a2)))

def readExpr : QuotedTree → Option Lean.Expr
  | .leaf => none
  | .node t p =>
    match TreeCode.getNat t, p with
    | some 0, a0 => do return .bvar (← natural.read a0)
    | some 1, a0 => do return .fvar (← freeId.read a0)
    | some 2, a0 => do return .mvar (← metaId.read a0)
    | some 3, a0 => do return .sort (← level.read a0)
    | some 4, (.node a0 a1) => do return .const (← symbol.read a0) (← level.list.read a1)
    | some 5, (.node a0 a1) => do return .app (← readExpr a0) (← readExpr a1)
    | some 6, (.node a0 (.node a1 (.node a2 a3))) => do return .lam (← symbol.read a0) (← readExpr a1) (← readExpr a2) (← binder.read a3)
    | some 7, (.node a0 (.node a1 (.node a2 a3))) => do return .forallE (← symbol.read a0) (← readExpr a1) (← readExpr a2) (← binder.read a3)
    | some 8, (.node a0 (.node a1 (.node a2 (.node a3 a4)))) => do return .letE (← symbol.read a0) (← readExpr a1) (← readExpr a2) (← readExpr a3) (← boolean.read a4)
    | some 9, a0 => do return .lit (← literal.read a0)
    | some 10, (.node a0 a1) => do return .mdata (← metadata.read a0) (← readExpr a1)
    | some 11, (.node a0 (.node a1 a2)) => do return .proj (← symbol.read a0) (← natural.read a1) (← readExpr a2)
    | _, _ => none

theorem expr_back (x : Lean.Expr) : readExpr (putExpr x) = some x := by
  induction x <;> simp [putExpr,readExpr,TreeCode.getNat_nat,Codec.back, *]

def expr : Codec Lean.Expr := ⟨putExpr,readExpr,expr_back⟩

theorem expression_roundtrip (x : Lean.Expr) : expr.decode (expr.term x) = some x :=
  expr.roundtrip x

end Hstar.KernelQuote
