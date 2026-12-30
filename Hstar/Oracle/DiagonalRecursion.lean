module

public import Hstar.Oracle.DiagonalLifting
import Hstar.Oracle.CompletedOrder

/-! # A fixed point for equality on generated data

Correctness needs the comparison equation only on two constructor
applications. The fixed point obtained from a decoder supplies such
an equation even if the decoder is specified only on the datatype.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Diagonal
open Generation.Layer
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "B" => embed (Algebra.denote Term.b)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)

variable {F : Family} {u f k s : Completion} {D : Set Completion}

theorem Lifts.solve (h : Lifts F u) (m : Monotone F) (g : Generates F f D)
    (step : ∀ x ∈ F D, ∀ y ∈ F D, app (app s (app f x)) (app f y) =
      app (app (app u s) x) y) : Certified D s := by
  let X := {x ∈ D | app (app s x) x = I ∧ ∀ y ∈ D, y ≠ x → app (app s x) y = BOT}
  have rows : Matches X D s := fun _ hx => hx.2
  have sub : X ⊆ D := fun _ hx => hx.1
  have pool : D ⊆ app f '' F D := g.least _ (Set.image_mono (m g.closed))
  suffices app f '' F X ⊆ X from matches_iff.mp fun _ hx => (g.least X this hx).2
  rintro _ ⟨x,hx,rfl⟩
  have i := h rows x hx
  have j := m sub hx
  refine ⟨g.closed ⟨_,j,rfl⟩,(step _ j _ j).trans i.1,?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := pool hy
  intro ne
  exact (step _ j _ hz).trans (i.2 _ hz fun e => ne (congrArg (app f) e))

def step (u k : Completion) := comp (app B (Orbit.shift k)) (comp (Orbit.shift k) u)

def compare (u k : Completion) := app Y (step u k)

theorem step_at (u k r x y : Completion) :
    app (app (app (step u k) r) x) y = app (app (app u r) (app k x)) (app k y) := by
  rw [step,comp_apply,comp_apply]
  change app (app (comp _ _) _) _ = _
  rw [comp_apply,Orbit.shift_at,Orbit.shift_at]

theorem compare_at (u k x y : Completion) :
    app (app (compare u k) x) y =
      app (app (app u (compare u k)) (app k x)) (app k y) := by
  conv_lhs => rw [compare,Samples.fixed_at,step_at]
  rfl

theorem Lifts.certified (h : Lifts F u) (m : Monotone F) (g : Generates F f D)
    (decode : ∀ x ∈ F D, app k (app f x) = x) :
    Certified D (compare u k) := by
  apply h.solve m g
  intro x hx y hy
  rw [compare_at,decode x hx,decode y hy]

end Hstar.Observation.Completion.Diagonal
