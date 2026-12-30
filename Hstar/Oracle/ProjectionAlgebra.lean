module

import Hstar.Oracle.CompletedLimits
public import Hstar.A.CompletedPairs
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedOrder

/-! # Induction at an arbitrary idempotent program

An object consists of just a program and the equation expressing
idempotence. Morphisms are ordinary programs normalized at both ends.
No encoding, enumeration, decidable equality or join preservation is
required. All comparisons use the completed observation order.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)

structure Projection where
  pr : Completion
  idem : ∀ x, app pr (app pr x) = app pr x

namespace Projection

variable (P Q R : Projection)

theorem unit_idem (x : Completion) : app I (app I x) = app I x := identity_apply _

def unit : Projection := ⟨I,unit_idem⟩

local notation "V" => embed (Algebra.denote Term.closure)

theorem closure_idem (a x : Completion) :
    app (app V a) (app (app V a) x) = app (app V a) x :=
  closure_fixed (map_closure_le a x)

def ofClosure (a : Completion) : Projection := ⟨app V a,closure_idem a⟩

def base := app P.pr BOT

def norm (f : Completion) := comp P.pr (comp f Q.pr)

/-- Insert the indicated intermediate projection, leaving the endpoints raw. -/
def through (f g : Completion) := comp f (comp P.pr g)

theorem norm_at (f x : Completion) :
    app (P.norm Q f) x = app P.pr (app f (app Q.pr x)) := by
  rw [norm, comp_apply, comp_apply]

theorem through_at (f g x : Completion) :
    app (P.through f g) x = app f (app P.pr (app g x)) := by
  rw [through, comp_apply, comp_apply]

theorem norm_left (f x : Completion) :
    app P.pr (app (P.norm Q f) x) = app (P.norm Q f) x := by
  rw [norm_at, P.idem]

theorem norm_right (f x : Completion) :
    app (P.norm Q f) (app Q.pr x) = app (P.norm Q f) x := by
  rw [norm_at, Q.idem, norm_at]

theorem norm_mono {f g : Completion} (h : f ≤ g) : P.norm Q f ≤ P.norm Q g :=
  comp_mono le_rfl (comp_mono h le_rfl)

theorem norm_norm (f : Completion) : P.norm Q (P.norm Q f) = P.norm Q f := by
  apply ext_app
  intro x
  rw [norm_at, norm_right, norm_left]

theorem norm_identity : P.norm P I = P.pr := by
  apply ext_app
  intro x
  rw [norm_at, identity_apply, idem]

theorem norm_through (f g : Completion) :
    P.norm R (Q.through f g) = comp (P.norm Q f) (Q.norm R g) := by
  apply ext_app
  intro x
  rw [comp_apply, norm_at, through_at, norm_at, norm_at, Q.idem]

theorem norm_through_at (f g x : Completion) :
    app (P.norm R (Q.through f g)) x = app (P.norm Q f) (app (Q.norm R g) x) := by
  rw [P.norm_through Q, comp_apply]

theorem through_assoc (f g h : Completion) :
    Q.through (P.through f g) h = P.through f (Q.through g h) := by
  apply ext_app
  intro x
  simp only [through_at]

theorem norm_order (f g : Completion) :
    P.norm Q f ≤ P.norm Q g ↔
      ∀ x, app Q.pr x = x → app P.pr (app f x) ≤ app P.pr (app g x) := by
  constructor
  · intro h x hx
    simpa only [norm_at,hx] using app_mono h (le_refl x)
  intro h
  apply le_of_app_le
  intro x
  rw [norm_at,norm_at]
  exact h _ (Q.idem x)

/-- Only the bottom of the retract can be postfixed. -/
def Total (f : Completion) :=
  ∀ x, app P.pr x ≤ app (P.norm P f) x → app P.pr x ≤ P.base

variable {P Q R} {f g : Completion}

theorem Total.bound (h : P.Total f) {x : Completion}
    (hx : x ≤ app (P.norm P f) x) : x ≤ P.base := by
  have e := app_mono (le_refl (P.norm P f)) hx
  have b := h _ ((P.norm_left P f x).le.trans e)
  rw [norm_left] at b
  exact hx.trans b

theorem Total.strict (h : P.Total f) : app (P.norm P f) BOT = P.base := by
  have inc : P.base ≤ app (P.norm P f) BOT := by
    rw [norm_at]
    exact app_mono le_rfl (embed_bot_le _)
  have l := app_mono (le_refl (P.norm P f)) inc
  rw [base, norm_right] at l
  exact le_antisymm (h.bound l) inc

theorem Total.down (h : P.Total g) (le : P.norm P f ≤ P.norm P g) : P.Total f :=
  fun x hx => h x (hx.trans (app_mono le le_rfl))

/-- The two legs can go between different retracts. -/
theorem Total.rotate (h : Q.Total (P.through g f))
    (strict : app (P.norm Q f) BOT = P.base) : P.Total (Q.through f g) := by
  intro x hx
  rw [norm_through_at] at hx
  have e := app_mono (le_refl (Q.norm P g)) hx
  rw [norm_right, ← norm_through_at] at e
  have b := app_mono (le_refl (P.norm Q f)) (h.bound e)
  rw [base, norm_right, strict] at b
  exact hx.trans b

theorem total_square (P : Projection) (f : Completion) :
    P.Total (P.through f f) ↔ P.Total f := by
  constructor
  · intro h x hx
    apply h
    rw [norm_through_at]
    have e := app_mono (le_refl (P.norm P f)) hx
    rw [norm_right] at e
    exact hx.trans e
  intro h x hx
  rw [norm_through_at] at hx
  let u := P.norm P f
  have a : app u x ≤ app u (app P.pr x ⊔ app u x) := by
    exact (P.norm_right P f x).ge.trans (app_mono le_rfl le_sup_left)
  have b : app P.pr x ≤ app u (app P.pr x ⊔ app u x) :=
    hx.trans (app_mono le_rfl le_sup_right)
  exact le_sup_left.trans (h.bound (sup_le b a))

theorem Total.simulate (h : Q.Total g) {r l : Completion}
    (sim : Q.norm P (P.through r f) ≤ Q.norm P (Q.through g r))
    (back : P.pr ≤ P.norm P (Q.through l r))
    (strict : app (P.norm Q l) BOT = P.base) : P.Total f := by
  intro x hx
  have e := app_mono sim (le_refl x)
  rw [norm_through_at, norm_through_at] at e
  have v := app_mono (le_refl (Q.norm P r)) hx
  rw [norm_right] at v
  have t := app_mono (le_refl (P.norm Q l)) (h.bound (v.trans e))
  rw [base, norm_right, strict] at t
  have inc := app_mono back (le_refl x)
  rw [norm_through_at] at inc
  exact inc.trans t

end Projection
end Hstar.Observation.Completion
