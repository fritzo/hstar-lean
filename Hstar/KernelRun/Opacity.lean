module

public import Hstar.KernelQuote.Constants
public import Hstar.KernelQuote.Replay
public import Hstar.KernelQuote.Verifier

/-! # A checker cannot be recovered from the external interface alone -/

@[expose] public section
namespace Hstar.KernelRun

local infixl:70 " ▹ " => Term.app

open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom

open KernelQuote PartrecCompiler
namespace Boundary

/-- The type of the external entry point, omitting the foreign calling convention. -/
abbrev External := Lean.Kernel.Environment → USize → USize → Lean.Declaration →
  Option IO.CancelToken → Except Lean.Kernel.Exception Lean.Kernel.Environment

def passed (ext : External) (env : Lean.Kernel.Environment) (fuel depth : USize)
    (g : Lean.ConstantVal) (p : Lean.Expr) :=
  (ext env fuel depth (trial g p) none).isOk = true

def label (t : Term) : Lean.Expr :=
  .lam (.num .anonymous (encodeTerm t)) (.const ``True []) (.bvar 0) .default

def miss (g : Lean.ConstantVal) (d : Lean.Declaration) :=
  ∃ t, trial g (label t) = d ∧
    ¬ Proves Head.rules (.nle (t ▹ header.term g ▹ expr.term (label t)) BOT)

/-- A mathematical countermodel for the signature. It is deliberately noncomputable. -/
noncomputable def diagonal (g : Lean.ConstantVal) : External := by
  classical
  exact fun env _ _ d _ => if miss g d then .ok env else .error (.other "")

theorem diagonal_spec (g : Lean.ConstantVal) (env : Lean.Kernel.Environment)
    (fuel depth : USize) (t : Term) :
    passed (diagonal g) env fuel depth g (label t) ↔
    ¬ Proves Head.rules (.nle (t ▹ header.term g ▹ expr.term (label t)) BOT) := by
  classical
  have h (d : Lean.Declaration) :
      ((diagonal g) env fuel depth d none).isOk = true ↔ miss g d := by
    by_cases k : miss g d <;> simp [diagonal,k,Except.isOk,Except.toBool]
  rw [passed,h]
  constructor
  · rintro ⟨u,e,k⟩
    have l : label u = label t := congrArg Lean.TheoremVal.value
      (Lean.Declaration.thmDecl.inj e)
    cases encodeTerm_injective (Lean.Name.num.inj (Lean.Expr.lam.inj l).1).2
    exact k
  exact fun k => ⟨t,rfl,k⟩

theorem signature_insufficient (g : Lean.ConstantVal) (env : Lean.Kernel.Environment)
    (fuel depth : USize) :
    ∃ ext : External, ¬ Effective header expr (passed ext env fuel depth) := by
  refine ⟨diagonal g,?_⟩
  intro h
  obtain ⟨f,k⟩ := build_verifier _ _ _ h
  have e := k.check (fun _ h => h) Head.certified g (label f)
  exact iff_not_self (e.trans (diagonal_spec ..))

end Boundary

end Hstar.KernelRun
