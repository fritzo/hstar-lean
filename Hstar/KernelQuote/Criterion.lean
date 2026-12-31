module

public import Hstar.KernelQuote.Verifier
import Hstar.KernelQuote.Convergence
public import Hstar.KernelQuote.Replay

/-! # Equivalence between effective source checking and a finite Horn verifier -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior ClosedLambda
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work
local notation "BOT" => Term.bottom

def uncurry (f : Term) : Term :=
  Expr.closeFin (v0 ⋆ .const .bottom ⋆ .const f).bindFin

theorem uncurry_apply (f : Term) (g p : Behavior) :
    val (uncurry f) ◇ quotedNode g p = val f ◇ g ◇ p := by
  have h (z : Behavior) : val (uncurry f) ◇ z = z ◇ val BOT ◇ val f := by
    simp only [uncurry,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
    rfl
  rw [h,quotedNode_apply]

theorem effective_iff {α β : Type} (goals : Codec α) (proofs : Codec β)
    (R : α → β → Prop) :
    Effective goals proofs R ↔ ∃ f, Verifies goals proofs R f := by
  refine ⟨build_verifier goals proofs R, ?_⟩
  rintro ⟨f,h⟩
  apply observable_re
  refine ⟨uncurry f,fun i j ⟨g,w⟩ => ?_⟩
  have hw := h i j g w
  rw [Head.exact i j,app_value,app_value] at hw
  rw [Head.exact i j,app_value]
  change val (uncurry f) ◇ quotedNode (val (goals.term g)) (quoteTree w) ≠ ⊥ ↔ _
  rw [uncurry_apply]
  exact hw

variable (sig : Signature) (env : Lean.Kernel.Environment) (fuel depth : USize)

def Accepted (goal : Program) (p : Program) : Prop :=
  sig.replay env fuel depth goal p = true

theorem kernel_criterion :
    Effective program program (Accepted sig env fuel depth) ↔
      ∃ f, Verifies program program (Accepted sig env fuel depth) f :=
  effective_iff _ _ _

/-- The same verifier checks an offered body and searches without one. -/
theorem kernel_reduction (h : Effective program program (Accepted sig env fuel depth)) :
    ∃ f : Term, ∀ {s : Bundle}, Head.rules ⊆ s → Certified s →
      ∀ g, (∀ p, Proves s (.nle (f ▹ program.term g ▹ program.term p) BOT) ↔
          sig.replay env fuel depth g p = true) ∧
        (Proves s (.nle (search f ▹ program.term g) BOT) ↔
          ∃ p, sig.replay env fuel depth g p = true) := by
  obtain ⟨f,k⟩ := (kernel_criterion sig env fuel depth).mp h
  exact ⟨f,fun i j g => ⟨k.check i j g, k.search i j g⟩⟩

end Hstar.KernelQuote
