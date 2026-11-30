module

public import Hstar.QuotedTree
public import Hstar.Cut.Program

/-!
# Finite tree codes for the pair checker's syntax

Decoders inspect only finite syntax. Variable indices are checked against
the supplied scope. These are host-level algorithms and round-trip proofs;
their tree-program realizers are a separate implementation obligation.
-/

@[expose] public section

namespace Hstar

deriving instance DecidableEq for EtaProjection
deriving instance DecidableEq for CutProgram

namespace TreeCode

def nat : Nat → QuotedTree
  | 0 => .leaf
  | n + 1 => .node .leaf (nat n)

def getNat : QuotedTree → Option Nat
  | .leaf => some 0
  | .node .leaf n => Nat.succ <$> getNat n
  | _ => none

theorem getNat_nat (n : Nat) : getNat (nat n) = some n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [nat, getNat, ih]
    rfl

def tag (n : Nat) (payload : QuotedTree := .leaf) : QuotedTree := .node (nat n) payload

def list {α : Type} (encode : α → QuotedTree) : List α → QuotedTree
  | [] => .leaf
  | x :: xs => .node (encode x) (list encode xs)

def getList {α : Type} (decode : QuotedTree → Option α) : QuotedTree → Option (List α)
  | .leaf => some []
  | .node x xs => do return (← decode x) :: (← getList decode xs)

theorem getList_list {α : Type} (encode : α → QuotedTree) (decode : QuotedTree → Option α)
    (h : ∀ x, decode (encode x) = some x) (xs : List α) : getList decode (list encode xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [list, getList, h, ih]
    rfl

def projection : EtaProjection → QuotedTree
  | .bot => tag 0
  | .identity => tag 1
  | .join a b => tag 2 (.node (projection a) (projection b))
  | .arrow a b => tag 3 (.node (projection a) (projection b))

def getProjection : QuotedTree → Option EtaProjection
  | .leaf => none
  | .node t payload => match getNat t, payload with
    | some 0, _ => some .bot
    | some 1, _ => some .identity
    | some 2, .node a b => do return .join (← getProjection a) (← getProjection b)
    | some 3, .node a b => do return .arrow (← getProjection a) (← getProjection b)
    | _, _ => none

theorem getProjection_projection (p : EtaProjection) : getProjection (projection p) = some p := by
  induction p with
  | bot => rfl
  | identity => rfl
  | join a b ha hb =>
    simp only [projection, tag, getProjection, getNat_nat, ha, hb]
    rfl
  | arrow a b ha hb =>
    simp only [projection, tag, getProjection, getNat_nat, ha, hb]
    rfl

def program {n : Nat} : CutProgram n → QuotedTree
  | .var v => tag 0 (nat v.val)
  | .bot => tag 1
  | .top => tag 2
  | .app f x => tag 3 (.node (program f) (program x))
  | .join f x => tag 4 (.node (program f) (program x))
  | .lam b => tag 5 (program b)
  | .kon b => tag 6 (program b)
  | .cut p b => tag 7 (.node (projection p) (program b))

def getProgram (n : Nat) : QuotedTree → Option (CutProgram n)
  | .leaf => none
  | .node t payload => match getNat t, payload with
    | some 0, v => do
      let v ← getNat v
      if hv : v < n then some (.var ⟨v, hv⟩) else none
    | some 1, _ => some .bot
    | some 2, _ => some .top
    | some 3, .node f x => do return .app (← getProgram n f) (← getProgram n x)
    | some 4, .node f x => do return .join (← getProgram n f) (← getProgram n x)
    | some 5, b => .lam <$> getProgram (n + 1) b
    | some 6, b => .kon <$> getProgram n b
    | some 7, .node p b => do return .cut (← getProjection p) (← getProgram n b)
    | _, _ => none

theorem getProgram_program {n : Nat} (p : CutProgram n) : getProgram n (program p) = some p := by
  induction p with
  | var v =>
    simp only [program, tag, getProgram, getNat_nat]
    change (if hv : v.val < _ then some (CutProgram.var ⟨v.val, hv⟩) else none) = some (.var v)
    simp only [v.isLt, reduceDIte]
  | bot => rfl
  | top => rfl
  | app f x hf hx =>
    simp only [program, tag, getProgram, getNat_nat, hf, hx]
    rfl
  | join f x hf hx =>
    simp only [program, tag, getProgram, getNat_nat, hf, hx]
    rfl
  | lam b hb =>
    simp only [program, tag, getProgram, getNat_nat, hb]
    rfl
  | kon b hb =>
    simp only [program, tag, getProgram, getNat_nat, hb]
    rfl
  | cut p b hb =>
    simp only [program, tag, getProgram, getNat_nat, getProjection_projection, hb]
    rfl

end TreeCode
end Hstar
