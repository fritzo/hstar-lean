module

public import Hstar.KernelQuote.Context
import Hstar.KernelQuote.Convergence

/-! # The limits of syntax erasure under two notions of equality -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work hiding embed
local notation "BOT" => Term.bottom

open Observation (Completion)

variable {s : Bundle} (R : Judgement) (q : Lean.Expr → Term)

/-- A compositional encoding must respect the observations of all contexts.
No semantic or consistency hypothesis is needed here. -/
theorem provable_bound
    (frame : ∀ f : Frame, ∀ x y, Proves s (.eq (q x) (q y)) →
      Proves s (.eq (q (f.fill x)) (q (f.fill y))))
    (test : ∀ x y, Proves s (.eq (q x) (q y)) → ∀ g, R x g → R y g)
    {x y : Lean.Expr} (h : Proves s (.eq (q x) (q y))) :
    view R x = view R y := by
  exact le_antisymm (greatest R (S := fun a b => Proves s (.eq (q a) (q b))) frame test h)
    (greatest R (S := fun a b => Proves s (.eq (q a) (q b))) frame test (.symm h))

/-- For a success judgment even unproved semantic order constrains erasure. -/
theorem semantic_bound (i : Head.rules ⊆ s) (j : Certified s)
    (frame : ∀ f : Frame, ∃ u : Term, ∀ x, val (q (f.fill x)) = val u ◇ val (q x))
    (test : ∀ g, ∃ d : Term, ∀ x, Proves s (.nle (d ▹ q x) BOT) ↔ R x g)
    {x y : Lean.Expr} (h : val (q x) ≤ val (q y)) :
    view R x ≤ view R y := by
  refine greatest R (S := fun a b => val (q a) ≤ val (q b)) ?_ ?_ h
  · intro f a b e
    obtain ⟨u,k⟩ := frame f
    rw [k,k]
    exact app_mono le_rfl e
  intro a b e g h
  obtain ⟨d,k⟩ := test g
  rw [← k,Head.exact i j,app_value] at h ⊢
  exact fun z => h (le_bot_iff.mp ((app_mono (le_refl (val d)) e).trans z.le))

end Hstar.KernelQuote
