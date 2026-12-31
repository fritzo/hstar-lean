module

public import Hstar.KernelQuote.Codec

/-! # Logarithmic numerals, character strings and signed literals -/

@[expose] public section
namespace Hstar.KernelQuote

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
def small : Codec UInt32 := natural.via UInt32.toNat UInt32.ofNat (fun _ => UInt32.ofNat_toNat)
def position : Codec String.Pos.Raw := natural.via String.Pos.Raw.byteIdx String.Pos.Raw.mk
  (fun _ => rfl)

def integer : Codec Int where
  put
    | .ofNat n => .node .leaf (natural.put n)
    | .negSucc n => .node (.node .leaf .leaf) (natural.put n)
  read
    | .node .leaf n => Int.ofNat <$> natural.read n
    | .node (.node .leaf .leaf) n => Int.negSucc <$> natural.read n
    | _ => none
  back x := by cases x <;> simp [Codec.back]

end Hstar.KernelQuote
