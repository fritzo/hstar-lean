module

public import Hstar.KernelRun.Tape
public import Hstar.KernelRun.Machine

/-! # Compiler correctness for every finite binary tape controller -/

@[expose] public section
namespace Hstar.KernelRun

namespace Tape
variable {n : Nat}

def lookup : List Block → Reg → Block
  | [], _ => .reject
  | b :: bs, test => .branch test b (lookup bs test.right)

theorem lookup_index (bs : List Block) (k : Nat) (x : QuotedTree) (z : Reg)
    (e : Reg.get x z = TreeCode.nat k) :
    Block.step x (lookup bs z) = Block.step x (bs[k]?.getD .reject) := by
  induction bs generalizing k z with
  | nil => rfl
  | cons b bs ih =>
    rw [lookup,Block.step,e]
    cases k with
    | zero => rfl
    | succ k => exact ih k z.right (by rw [Reg.get,e]; rfl)

namespace Controller

variable (d : Controller n)

def block := lookup (List.ofFn (dispatch d)) (.left .input)

def machine : Machine :=
  ⟨.pair (.lit (TreeCode.nat d.start.val)) (.pair (.lit .leaf) .input),d.block⟩

theorem one (i : Fin n) (t : Cells) :
    Block.step (config i t) d.block = signal t (d.action i t.seen) := by
  rw [block,lookup_index _ i.val _ _ rfl]
  simpa [List.getElem?_ofFn] using dispatch_step d i t

theorem simulates (i : Fin n) (t : Cells) :
    d.block.Accepts (config i t) ↔ Hits d i t := by
  constructor
  · intro h
    generalize e : config i t = x at h
    induction h generalizing i t with
    | stop a =>
      rw [← e,one] at a
      cases w : d.action i t.seen with
      | stop b =>
        rw [w] at a
        cases b
        · contradiction
        exact .stop w
      | go b dir j => rw [w] at a; contradiction
    | more a _ ih =>
      rw [← e,one] at a
      cases w : d.action i t.seen with
      | stop b => rw [w] at a; cases b <;> contradiction
      | go b dir j =>
        rw [w,signal] at a
        exact .go w (ih _ _ (Signal.resume.inj a))
  intro h
  induction h with
  | stop e => exact .stop (by rw [one,e]; rfl)
  | go e _ ih => exact .more (by rw [one,e]; rfl) ih

theorem machine_iff (l : List Bool) :
    d.machine.Accepts (Wire.word l) ↔ d.Accepts l :=
  d.simulates d.start ⟨[],l⟩

end Controller
end Tape

end Hstar.KernelRun
