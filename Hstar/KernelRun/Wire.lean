module

public import Hstar.QuotedTree
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.SetLike

/-! # An exact self-delimiting bit protocol for the host kernel -/

@[expose] public section
namespace Hstar.KernelRun

namespace Wire

/-- A leaf starts with zero. A node starts with one, followed by both children. -/
def bits : QuotedTree → List Bool
  | .leaf => [false]
  | .node a b => true :: bits a ++ bits b

def parse : Nat → List Bool → Option (QuotedTree × List Bool)
  | 0, _ | _, [] => none
  | _+1, false :: l => some (.leaf,l)
  | n+1, true :: l => do
    let (a,r) ← parse n l
    let (b,s) ← parse n r
    return (.node a b,s)

theorem parse_bits (x : QuotedTree) (n : Nat) (l : List Bool) (h : (bits x).length ≤ n) :
    parse n (bits x ++ l) = some (x,l) := by
  induction x generalizing n l with
  | leaf => cases n <;> simp_all [bits,parse]
  | node a b i j =>
    cases n with
    | zero => simp [bits] at h
    | succ n =>
      simp only [bits,List.length_cons,List.length_append] at h
      simp [bits,parse,List.append_assoc,i n (bits b ++ l) (by omega),j n l (by omega)]

theorem parse_sound {n : Nat} {l s : List Bool} {x : QuotedTree}
    (h : parse n l = some (x, s)) : l = bits x ++ s := by
  induction n generalizing l s x with
  | zero => contradiction
  | succ n ih =>
    cases l with
    | nil => contradiction
    | cons a l =>
      cases a with
      | false =>
        simp only [parse,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        rfl
      | true =>
        rw [parse] at h
        obtain ⟨⟨a,u⟩,i,k⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨b,v⟩,j,r⟩ := Option.bind_eq_some_iff.mp k
        cases Option.some.inj r
        rw [ih i,ih j]
        simp [bits]

/-- A tape reader needs no end marker, even when the blank symbol is zero. -/
theorem prefix_free {x y : QuotedTree} {u v : List Bool}
    (h : bits x ++ u = bits y ++ v) : x = y ∧ u = v := by
  let n := max (bits x).length (bits y).length
  have a := parse_bits x n u (le_max_left ..)
  rw [h,parse_bits y n v (le_max_right ..)] at a
  exact (Prod.mk.inj (Option.some.inj a.symm))

def read (l : List Bool) : Option QuotedTree := do
  let (x,[]) ← parse l.length l | none
  return x

theorem read_iff (l : List Bool) (x : QuotedTree) : read l = some x ↔ l = bits x := by
  constructor
  · intro h
    obtain ⟨⟨t,_ | ⟨_,_⟩⟩,i,k⟩ := Option.bind_eq_some_iff.mp h
    · cases Option.some.inj k
      simpa using parse_sound i
    contradiction
  rintro rfl
  have h := parse_bits x (bits x).length [] le_rfl
  rw [List.append_nil] at h
  simp [read,h]

end Wire

end Hstar.KernelRun
