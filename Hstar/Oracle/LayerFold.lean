module

public import Hstar.Oracle.LayerAction
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.LayerArithmetic
import Hstar.Oracle.LayerStrength

/-! # Local fold comparison, uniqueness and exact reconstruction on the whole datatype
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Generation.Layer
local notation "I" => embed (Algebra.denote Term.identity)

open DataTerms
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "B" => embed (Algebra.denote Term.b)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)

namespace Shape
variable (a : Shape) (dec : Term) (b : Completion)

/-- Unpack, apply the recursive call to all recursive positions, and
feed the resulting layer to b. -/
def body := comp (app B b) (comp (Orbit.shift (value dec)) (value a.action))

def fold := app Y (a.body dec b)

def foldTerm (a : Shape) (dec u : Term) :=
  Term.leastFixedPoint ▹ ((Term.b ▹ u) ◆ shift dec ◆ a.action)

theorem value_fold (u : Term) : value (a.foldTerm dec u) = a.fold dec (value u) := by
  simp only [foldTerm,shift,value_app,value_comp]
  rfl

theorem body_at (r x : Completion) :
    app (app (a.body dec b) r) x = app b (app (a.map r) (app (value dec) x)) := by
  rw [body,comp_apply,comp_apply]
  change app (comp b _) _ = _
  rw [comp_apply,Orbit.shift_at]
  rfl

theorem fixed : app (a.body dec b) (a.fold dec b) = a.fold dec b := by
  unfold fold
  approximate_completion
  rw [Behavior.leastFixedPoint_apply,← Behavior.fixed_unfold]

def restrictTo (a : Shape) (f : Term) := guard (value (enumTerm a.transformer f))

variable {a dec b} {f : Term} {p q : Completion}

namespace Checks
variable (h : a.Checks f dec)
include h

theorem comparison (p q : Completion) :
    app (a.restrictTo f) p ≤ app (a.restrictTo f) q ↔
      ∀ x ∈ a.data f, app p x ≤ app q x := h.whole.2 p q

theorem computation {x : Completion} (hx : x ∈ a.layer (a.data f)) :
    app (a.fold dec b) (app (value f) x) = app b (app (a.map (a.fold dec b)) x) := by
  conv_lhs => rw [← a.fixed dec b]
  rw [body_at,(check_iff ..).mp h _ hx]

/-- Neither comparison has to hold outside the carrier. -/
theorem sandwich (l : app (a.restrictTo f) p ≤ app (a.restrictTo f) (app (a.body dec b) p))
    (r : app (a.restrictTo f) (app (a.body dec b) q) ≤ app (a.restrictTo f) q) :
    app (a.restrictTo f) p ≤ app (a.restrictTo f) q := by
  let X := {x ∈ a.data f | app p x ≤ app q x}
  have g := generated a.regular.mono (value f)
  have sub : X ⊆ a.data f := fun _ v => v.1
  have inc : app (value f) '' a.layer X ⊆ X := by
    rintro _ ⟨x,hx,rfl⟩
    have y := a.regular.mono sub hx
    have m : app (value f) x ∈ a.data f := g.closed ⟨_,y,rfl⟩
    refine ⟨m,((h.comparison ..).mp l _ m).trans (le_trans ?_ ((h.comparison ..).mp r _ m))⟩
    rw [body_at,body_at,(check_iff ..).mp h _ y]
    exact app_mono le_rfl (map_mono (fun _ v => v.2) hx)
  exact (h.comparison ..).mpr fun _ v => (g.least X inc v).2

theorem unique (u : app (a.restrictTo f) (app (a.body dec b) p) = app (a.restrictTo f) p) :
    app (a.restrictTo f) p = app (a.restrictTo f) (a.fold dec b) :=
  le_antisymm (h.sandwich u.ge (by rw [fixed])) (h.sandwich (b := b) (by rw [fixed]) u.le)

theorem reconstruct :
    app (a.restrictTo f) (a.fold dec (value f)) = app (a.restrictTo f) I := by
  apply Eq.symm
  apply h.unique
  have g := generated a.regular.mono (value f)
  have m (x : Completion) (hx : x ∈ a.data f) :
      app (app (a.body dec (value f)) I) x = app I x := by
    obtain ⟨y,n,rfl⟩ := (g.unfold a.regular).ge hx
    rw [body_at,(check_iff ..).mp h _ n,map_id n,identity_apply]
  exact le_antisymm ((h.comparison ..).mpr fun x hx => (m x hx).le)
    ((h.comparison ..).mpr fun x hx => (m x hx).ge)

end Checks
end Shape

end Hstar.Observation.Completion.Generation.Layer
