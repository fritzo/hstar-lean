module

public import Hstar.KernelRun.Wire
public import Hstar.KernelQuote.Criterion

/-! # Kernel requests with a fixed environment and exact rejection off the grammar -/

@[expose] public section
namespace Hstar.KernelRun

open KernelQuote
namespace Wire

def payload := program.pair program

def send (g : Program) (p : Program) := bits (payload.put (g,p))

def decode (l : List Bool) := (read l).bind payload.check

theorem decode_iff (l : List Bool) (g : Program) (p : Program) :
    decode l = some (g,p) ↔ l = send g p := by
  simp [decode,Option.bind_eq_some_iff,read_iff,Codec.check_iff,send]

variable (sig : Signature) (env : Lean.Kernel.Environment) (fuel depth : USize)

/-- The executable entry point. The input cannot supply axioms or change the environment. -/
def driver (l : List Bool) : Bool :=
  match decode l with
  | none => false
  | some (g,p) => sig.replay env fuel depth g p

theorem driver_iff (l : List Bool) :
    driver sig env fuel depth l = true ↔ ∃ g p, l = send g p ∧ Accepted sig env fuel depth g p := by
  constructor
  · unfold driver
    split
    · intro h; contradiction
    next g p h => exact fun k => ⟨g,p,(decode_iff ..).mp h,k⟩
  rintro ⟨g,p,rfl,h⟩
  rw [driver,(decode_iff _ g p).mpr rfl]
  exact h

theorem tree_iff (g : Program) (t : QuotedTree) :
    driver sig env fuel depth (bits (.node (program.put g) t)) = true ↔
    ∃ p, program.put p = t ∧ Accepted sig env fuel depth g p := by
  rw [driver_iff]
  constructor
  · rintro ⟨u,p,e,k⟩
    have d := Option.some.inj (((read_iff (send u p) (.node (program.put g) t)).mpr
      e.symm).symm.trans ((read_iff _ (payload.put (u,p))).mpr rfl))
    obtain ⟨a,b⟩ := QuotedTree.node.inj d
    cases program.injective a
    exact ⟨p,b.symm,k⟩
  rintro ⟨p,rfl,k⟩
  exact ⟨g,p,rfl,k⟩

end Wire

end Hstar.KernelRun
