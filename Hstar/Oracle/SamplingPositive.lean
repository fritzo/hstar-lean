module

public import Hstar.Oracle.SamplingForced
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedInduction

/-! # A relation on programs for closing pointwise restrictions under recursion
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Samples
open Generation
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
/-- The left uses only evaluations preserved by the right. -/
def Uses (r s : Completion) := Supported (Domain s) r

/-- Preservation of this relation is a unary property of programs. -/
def Positive (u : Completion) := ∀ ⦃r s⦄, Uses r s → Uses (app u r) (app u s)

variable {r s t u v : Completion} {D : Completion → Prop}

theorem Supported.increase (h : Supported D r) {E : Completion → Prop}
    (e : ∀ x, D x → E x) : Supported E r :=
  fun f g d => h f g fun x p => d x (e x p)

theorem forced_self {x : Completion} (h : Forced (Domain r) x) : Domain r x :=
  domain_iff.mpr fun f => forced_eq.mp h _ _ fun _ a => domain_iff.mp a f

theorem Uses.includes (h : Uses r s) {x : Completion} (d : Domain r x) : Domain s x :=
  forced_self fun f g e => d.atPoint (h f g e)

theorem Uses.trans (h : Uses r s) (g : Uses s t) : Uses r t :=
  Supported.increase h fun _ d => g.includes d

theorem uses_self : Uses r r ↔ Restriction r :=
  ⟨fun d f g => ⟨fun h _ u => u.atPoint h,d f g⟩,fun h f g => (h f g).mpr⟩

theorem Uses.absorb (h : Uses r s) : comp r s = r := by
  apply ext_app
  intro f
  rw [comp_apply]
  exact le_antisymm (h _ _ fun _ d => (domain_iff.mp d _).le)
    (h _ _ fun _ d => (domain_iff.mp d _).ge)

theorem uses_iff (h : Restriction s) : Uses r s ↔ comp r s = r := by
  refine ⟨Uses.absorb,fun e f g d => ?_⟩
  have a := app_mono (le_refl r) ((h f g).mpr d)
  rwa [← comp_apply,← comp_apply,e] at a

theorem Positive.apply (h : Positive u) (g : Restriction r) : Restriction (app u r) :=
  uses_self.mp (h (uses_self.mpr g))

theorem Positive.compose (h : Positive u) (g : Positive v) : Positive (Completion.comp u v) := by
  intro r s a
  rw [comp_apply,comp_apply]
  exact h (g a)

theorem Positive.identity : Positive I := by
  intro r s a
  rwa [identity_apply,identity_apply]

theorem Positive.const (h : Restriction r) : Positive (app (embed (Algebra.denote Term.k)) r) := by
  intro s t _
  rw [k_apply,k_apply]
  exact uses_self.mpr h

theorem Supported.fixed (h : ∀ r, Supported D r → Supported D (app u r)) :
    Supported D (app Y u) := by
  have finite (n : ℕ) : Supported D (iter u n) := by
    induction n with
    | zero =>
      intro f g _
      rw [iter,bot_apply,bot_apply]
    | succ n ih => exact h _ ih
  intro f g a
  rw [← box_at]
  apply app_Y_le
  intro n
  rw [box_at]
  exact (finite n _ _ a).trans (app_mono (iter_le ..) le_rfl)

theorem fixed_at (u : Completion) : app Y u = app u (app Y u) := by
  approximate_completion
  rw [Behavior.leastFixedPoint_apply,← Behavior.fixed_unfold]

theorem Uses.fixed (d : ∀ r, Uses r s → Uses (app u r) s) : Uses (app Y u) s :=
  Supported.fixed d

theorem Positive.fixed (h : Positive u) : Restriction (app Y u) := by
  apply uses_self.mp
  apply Uses.fixed
  intro r d
  exact (fixed_at u).symm ▸ h d

end Samples

end Hstar.Observation.Completion
