module

public import Hstar.KernelQuote.Expression

/-! # Host replay of quoted requests against a fixed kernel environment -/

@[expose] public section
namespace Hstar.KernelQuote

/-- The goal and its permitted universe parameters are fixed by the verifier. -/
def trial (goal : Lean.ConstantVal) (proof : Lean.Expr) : Lean.Declaration :=
  .thmDecl ⟨goal,proof,[goal.name]⟩

/-- Use the actual host kernel. Acceptance is relative to its environment and budgets. -/
def accepts (env : Lean.Kernel.Environment) (fuel depth : USize)
    (goal : Lean.ConstantVal) (proof : Lean.Expr) : Bool :=
  match env.addDeclCore fuel depth (trial goal proof) none with
  | .ok _ => true
  | .error _ => false

/-- The serialized candidate controls only the proof, never the goal or the environment. -/
def replay (env : Lean.Kernel.Environment) (fuel depth : USize)
    (goal : Lean.ConstantVal) (t : Term) : Bool :=
  match expr.decode t with
  | none => false
  | some p => accepts env fuel depth goal p

variable (env : Lean.Kernel.Environment) (fuel depth : USize) (goal : Lean.ConstantVal)

theorem replay_term (p : Lean.Expr) :
    replay env fuel depth goal (expr.term p) = accepts env fuel depth goal p := by
  rw [replay,expr.roundtrip]

theorem replay_iff (t : Term) :
    replay env fuel depth goal t = true ↔
    ∃ p, expr.term p = t ∧ accepts env fuel depth goal p = true := by
  constructor
  · intro h
    unfold replay at h
    split at h
    · contradiction
    next p i => exact ⟨p,(expr.decode_iff _ _).mp i,h⟩
  rintro ⟨p,rfl,h⟩
  exact (replay_term ..).trans h

theorem replay_exists :
    (∃ t, replay env fuel depth goal t = true) ↔ ∃ p, accepts env fuel depth goal p = true := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨p,_,k⟩ := (replay_iff ..).mp h
    exact ⟨p,k⟩
  rintro ⟨p,h⟩
  exact ⟨_,(replay_term ..).trans h⟩

end Hstar.KernelQuote
