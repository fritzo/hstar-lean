module

public import Hstar.Oracle.PowerArithmeticModel
public import Hstar.Oracle.SourceArithmetic
public import Hstar.Oracle.SourceEncoding
import Hstar.Oracle.SourceTranslation

/-! # Open arithmetic formulas in the finite unary theory

Generalizing on the target side discharges one parameter at a time.
Consequently every proved target is true at every source assignment,
even for a derivation obtained independently of the compiler.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.LocalData
open Power (Ctx Pred Env)
open Power.Source (Formula)
open Sequent
variable {Γ : Ctx} {a : Finite.Alphabet}

/-- Close an open target using the same guard that introduced its variable. -/
theorem generalize_target {s : Power.Base} {p : Pred (s :: Γ)}
    (u : Theorem a (target a p)) : Theorem a (target a (.all s p)) := by
  apply (target_iff ..).mpr
  have g := (rules a).generalizeBound (p := context (domain a) Γ) (g := guardFor (domain a) s)
    (q := conclusion a p) ((target_iff a p).mp u)
  rw [conclusion, Language.translate]
  exact g

theorem correct_open (h : a.OrbitValid) (p : Pred Γ) (ρ : Env Γ)
    (u : Theorem a (target a p)) : Power.eval ρ p := by
  induction Γ with
  | nil => exact correct h p ρ u
  | cons s Γ ih =>
    let τ : Env Γ := fun i => ρ (.there i)
    have e : @Power.push _ _ τ (ρ .here) = @ρ := by
      funext t i
      cases i <;> rfl
    rw [← e]
    exact ih (.all s p) τ (generalize_target u) (ρ .here)

/-- Translation and soundness for the same term at every parameter context. -/
theorem source_strength (h : a.OrbitValid) (p : Formula Γ) :
    (Power.Source.Proof [] p → Theorem a (target a p.encode)) ∧
      (Theorem a (target a p.encode) → ∀ ρ : Env Γ, p.trueAt ρ) :=
  ⟨fun d => compile a d.compile,
   fun u ρ => (p.meaning ρ).mp (correct_open h p.encode ρ u)⟩

theorem source_hierarchy (label : Term) (p : Formula Γ) :
    let a := hierarchy label
    (Power.Source.Proof [] p → Theorem a (target a p.encode)) ∧
      (Theorem a (target a p.encode) → ∀ ρ : Env Γ, p.trueAt ρ) :=
  source_strength (admissible label) p

end Hstar.Observation.Completion.Reflection.LocalData
