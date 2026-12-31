module

public import Hstar.TreeCode

/-! # Exact quotation with finite trees and literal data -/

@[expose] public section
namespace Hstar.KernelQuote

/-! ## Exact quotation through finite Scott trees -/

section
open QuotedTree

/-- A permissive reader is enough to construct an exact decoder. -/
structure Codec (α : Type) where
  put : α → QuotedTree
  read : QuotedTree → Option α
  back : ∀ x, read (put x) = some x

namespace Codec
variable {α β : Type} (c : Codec α)

theorem injective : Function.Injective c.put :=
  fun a b e => Option.some.inj ((c.back a).symm.trans ((congrArg c.read e).trans (c.back b)))

def check (t : QuotedTree) : Option α := do
  let a ← c.read t
  if c.put a = t then some a else none

theorem check_iff (t : QuotedTree) (a : α) : c.check t = some a ↔ c.put a = t := by
  constructor
  · intro h
    obtain ⟨b,_,j⟩ := Option.bind_eq_some_iff.mp h
    split at j
    · cases Option.some.inj j
      assumption
    contradiction
  rintro rfl
  simp [check,back]

def pair (d : Codec β) : Codec (α × β) where
  put a := .node (c.put a.1) (d.put a.2)
  read
    | .node l r => do return (← c.read l, ← d.read r)
    | _ => none
  back a := by simp [back]

def list : Codec (List α) where
  put := TreeCode.list c.put
  read := TreeCode.getList c.read
  back := TreeCode.getList_list c.put c.read c.back

def via (f : β → α) (g : α → β) (h : ∀ x, g (f x) = x) : Codec β where
  put x := c.put (f x)
  read t := g <$> c.read t
  back x := by simp [back,h]

def term (x : α) : Term := Term.quoteTree (c.put x)

/-- Recognize the concrete spelling. Extensional separation is a different theorem. -/
def unquoteTree : Term → Option QuotedTree
  | .k => some .leaf
  | .app (.app f x) y => do
    if f = Term.quotedNode then return .node (← unquoteTree x) (← unquoteTree y)
    else none
  | _ => none

theorem unquoteTree_iff (x : Term) (t : QuotedTree) :
    unquoteTree x = some t ↔ Term.quoteTree t = x := by
  constructor
  · intro h
    cases x with
    | s | j => contradiction
    | k =>
      cases Option.some.inj h
      rfl
    | app fn y =>
      cases fn with
      | s | k | j => contradiction
      | app f x =>
        rw [unquoteTree] at h
        split at h
        · obtain ⟨l,a,b⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨r,e,j⟩ := Option.bind_eq_some_iff.mp b
          cases Option.some.inj j
          subst f
          rw [Term.quoteTree,(unquoteTree_iff x l).mp a,(unquoteTree_iff y r).mp e]
        contradiction
  rintro rfl
  induction t with
  | leaf => rfl
  | node x y i j => simp [Term.quoteTree,unquoteTree,i,j]

def decode (t : Term) := (unquoteTree t).bind c.check

theorem decode_iff (t : Term) (a : α) : c.decode t = some a ↔ c.term a = t := by
  simp only [decode,Option.bind_eq_some_iff,unquoteTree_iff,check_iff]
  simp [term]

theorem roundtrip (x : α) : c.decode (c.term x) = some x := (c.decode_iff _ _).mpr rfl

end Codec

namespace Transport

/-- An application is a pair with a nonempty first field and an empty second field. -/
@[match_pattern] def applyCode (f x : QuotedTree) := QuotedTree.node (.node f x) .leaf

def code : Term → QuotedTree
  | .s => .leaf
  | .k => .node .leaf .leaf
  | .j => .node .leaf (.node .leaf .leaf)
  | .app f x => applyCode (code f) (code x)

/-- Decode applications once for both checking and reflection. The last case is
reserved for rule parameters. Closed transfers recheck the canonical spelling. -/
def readTerm (parameter : QuotedTree → Term) : QuotedTree → Term
  | .leaf => .s
  | .node .leaf .leaf => .k
  | .node .leaf (.node ..) => .j
  | .node (.node f x) .leaf => .app (readTerm parameter f) (readTerm parameter x)
  | .node (.node ..) (.node i _) => parameter i

theorem read_code (parameter : QuotedTree → Term) (t : Term) :
    readTerm parameter (code t) = t := by
  induction t <;> simp_all [code,applyCode,readTerm]

end Transport
end

/-! ## Logarithmic numerals, character strings and signed literals -/

open QuotedTree

def boolean : Codec Bool where
  put b := if b then .node .leaf .leaf else .leaf
  read
    | .leaf => some false
    | .node .leaf .leaf => some true
    | _ => none
  back b := by cases b <;> rfl

def digits (n : Nat) : QuotedTree :=
  if n = 0 then leaf else node (boolean.put (n % 2 == 1)) (digits (n / 2))
termination_by n
decreasing_by omega

def number : QuotedTree → Option Nat
  | .leaf => some 0
  | .node b t => do
    let bit ← boolean.read b
    let n ← number t
    return 2 * n + (if bit then 1 else 0)

theorem number_digits (n : Nat) : number (digits n) = some n := by
  rw [digits]
  split
  · subst n; rfl
  · rw [number,boolean.back,number_digits (n / 2)]
    change some (2 * (n / 2) + (if n % 2 == 1 then 1 else 0)) = some n
    simp only [beq_iff_eq]
    split <;> congr 1 <;> omega
termination_by n
decreasing_by omega

def natural : Codec Nat := ⟨digits,number,number_digits⟩
def character : Codec Char := natural.via Char.toNat Char.ofNat Char.ofNat_toNat
def text : Codec String := character.list.via String.toList String.ofList
  (fun _ => String.ofList_toList)

end Hstar.KernelQuote
