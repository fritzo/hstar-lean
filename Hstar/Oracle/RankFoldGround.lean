module

public import Hstar.Oracle.RankFoldProof
public import Hstar.Oracle.SeededGround
import Hstar.Oracle.SeededLocalProof

/-! # Arithmetic over individual rank facts

Changing the rank computation leaves the set of all derived program
keys unchanged in the ground calculus.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.RankFold
open LocalData (term tags target)
open Seeded.Ground (setup conversion valid)
open Reflection.Finite (Alphabet Program)
open Power (Ctx Env)

theorem computes (a : Alphabet) : Computes (tags (setup a)) where
  s x y z := by
    refine Quotient.inductionOn₃ x y z ?_
    intro f g u
    exact conversion a (x := Term.app (.app (.app .s f) g) u)
      (y := Term.app (.app f u) (.app g u)) (Algebra.s_apply _ _ _)
  k x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro f g
    exact conversion a (x := Term.app (.app .k f) g) (y := f) (Algebra.k_apply _ _)

def Has (a : Alphabet) (x : Term) := Proof a Count (term a x)

variable {a : Alphabet} {Γ : Ctx}

/-- The two ways to compute products give the same derivable programs. -/
theorem ground_iff (h : a.OrbitValid) (x : Program (tags (setup a))) :
    Proof (setup a) Count x ↔ Seeded.Fused.Proof (setup a) x :=
  proof_iff (computes a) (LocalData.tags_valid (valid h))

theorem source (h : a.OrbitValid) (p : Power.Source.Formula Γ) :
    let b := setup a
    (Power.Source.Proof [] p → Has b (target b p.encode)) ∧
      (Has b (target b p.encode) → ∀ ρ : Env Γ, p.trueAt ρ) := by
  have m := Seeded.Ground.source h p
  exact ⟨fun d => (ground_iff h _).mpr (m.1 d), fun d => m.2 ((ground_iff h _).mp d)⟩

end Hstar.Observation.Completion.Reflection.RankFold
