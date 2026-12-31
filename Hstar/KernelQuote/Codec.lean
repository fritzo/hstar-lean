module

public import Hstar.TreeCode

/-! # Exact quotation through finite Scott trees -/

@[expose] public section
namespace Hstar.KernelQuote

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
def applyCode (f x : QuotedTree) := QuotedTree.node (.node f x) .leaf

def code : Term → QuotedTree
  | .s => .leaf
  | .k => .node .leaf .leaf
  | .j => .node .leaf (.node .leaf .leaf)
  | .app f x => applyCode (code f) (code x)

end Transport

end Hstar.KernelQuote
