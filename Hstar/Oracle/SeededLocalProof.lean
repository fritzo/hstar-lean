module

public import Hstar.Oracle.SeededLocal
public import Hstar.Oracle.SeededGround
import Hstar.Oracle.FormationReduce
import Hstar.Oracle.FeedbackStrength
import Hstar.Oracle.SourceTranslation
public import Hstar.Oracle.SeededFused

/-! # Deriving induction locally in the ground calculus
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
open LocalData Sequent
open Reflection.Finite (Alphabet Program)
open Board.Unary (key)
local infixl:70 " ▹ " => Term.app

namespace Seeded.Ground

variable {a : Alphabet}

theorem laws (a : Alphabet) :
    let b := setup a
    Guarded.Induction.LocalLaws (term b (normal b)) (term b (precompose b.s))
      (term b .closure) (term b .div) (term b (observe b)) (term b (Term.b ▹ Term.div)) (plus b) := by
  refine ⟨coreLaws (setup a) (given .strict) (given .least) (applyBox a) (given .cover),?_,?_⟩
  · intro f x
    exact Quotient.inductionOn₂ (s₁ := Finite.conversion (tags (setup a)))
      (s₂ := Finite.conversion (tags (setup a))) f x (read a)
  intro f x
  exact Quotient.inductionOn₂ (s₁ := Finite.conversion (tags (setup a)))
    (s₂ := Finite.conversion (tags (setup a))) f x (testAt a)

theorem hasInduction (a : Alphabet) :
    Board.Unary.Closed (Feedback.Formation.small (initial a) (base a)) (Fused.Proof (setup a)) where
  __ := Fused.closed (setup a)
  given _ := by
    let b := setup a
    let r := fun p q : Cell (Syntax b) => Fused.Proof b (key p q)
    have c : Logic r := rebase_logic (Fused.closed b).logic
      (term b b.z) (term b b.s) (term b b.fold)
    have g : Growth r (domain b) := Feedback.Formation.growth c
      (evaluations a) (Feedback.Formation.ready (base a))
    exact Guarded.Induction.localInduction c (laws a) (Fused.rule b) g

open Power (Ctx Pred Env)

theorem compile (a : Alphabet) {Γ : Ctx} {p : Pred Γ} (d : Power.Deriv .full p) :
    Fused.Has (setup a) (target (setup a) p) := by
  have u := (Feedback.Formation.reduce (evaluations a) (Feedback.Formation.ready (base a))
    rfl).contains ((initial a).compile (base a) d)
  rw [Fused.Has,setup,Feedback.Log.target_extend]
  exact (hasInduction a).contains u

theorem source (h : a.OrbitValid) {Γ : Ctx} (p : Power.Source.Formula Γ) :
    let b := setup a
    (Power.Source.Proof [] p → Fused.Has b (target b p.encode)) ∧
      (Fused.Has b (target b p.encode) → ∀ ρ : Env Γ, p.trueAt ρ) :=
  ⟨fun d => compile a d.compile,fun d ρ =>
    (p.meaning ρ).mp (Seeded.correct (valid h) p.encode ρ (Fused.Proof.embed d))⟩

end Seeded.Ground

end Hstar.Observation.Completion.Reflection
