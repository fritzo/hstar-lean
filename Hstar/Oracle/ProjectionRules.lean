module

public import Hstar.Oracle.ProjectionAlgebra
public import Hstar.Oracle.EquationReflection
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Alternative rules with independent goal and rule projections

Closure, generation and the sufficient strategy rule use only order,
composition and idempotence. The goal and rule spaces need not coincide.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection
open Reflection
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "BOT" => embed (⊥ : Behavior)

variable (P Q : Projection)

/-- On predicates, the programs for both premises and conclusions map
from the goals P to the rules Q. -/
def Closed (a b x : Completion) := app (Q.norm P b) x ≤ app (Q.norm P a) x

def Generates (a b p : Completion) := ∀ x, P.Closed Q a b x → app P.pr x ≤ app P.pr p

theorem generates_iff (a b p : Completion) :
    P.Generates Q a b p ↔
      NoRoot (counterexample (Q.norm P b) (Q.norm P a) P.pr (app K (app P.pr p))) := by
  rw [← entails_iff]
  simp only [Entails, k_apply, Generates, Closed]

theorem generates_total (a : Completion) : P.Generates P a I BOT ↔ P.Total a := by
  simp only [Generates, Closed, norm_identity, Total, base]

variable {P Q} {a b c d l p q x : Completion}

theorem Generates.weaken (h : P.Generates Q a b p)
    (ha : Q.norm P c ≤ Q.norm P a) (hb : Q.norm P b ≤ Q.norm P d) :
    P.Generates Q c d p := fun x hx =>
  h x ((app_mono hb le_rfl).trans (hx.trans (app_mono ha le_rfl)))

theorem Generates.restrict (h : P.Generates Q a b p) (le : app P.pr p ≤ app P.pr q) :
    P.Generates Q a b q := fun x hx => (h x hx).trans le

theorem Closed.route (h : P.Closed Q a b x) (cover : P.pr ≤ P.norm P (Q.through l b)) :
    app P.pr x ≤ app (P.norm P (Q.through l a)) x := by
  have inc := app_mono cover (le_refl x)
  rw [norm_through_at] at inc ⊢
  exact inc.trans (app_mono le_rfl h)

theorem Generates.fire (h : P.Generates Q a b p) (cover : P.pr ≤ P.norm P (Q.through l b)) :
    P.Generates Q a b (app (P.norm P (Q.through l a)) p) := by
  intro x hx
  have e := app_mono (le_refl (P.norm P (Q.through l a))) (h x hx)
  rw [norm_right, norm_right] at e
  rw [norm_left]
  exact (hx.route cover).trans e

theorem Generates.of_strategy (t : P.Total (Q.through l a))
    (cover : P.pr ≤ P.norm P (Q.through l b)) : P.Generates Q a b BOT :=
  fun x hx => t x (hx.route cover)

/-- A derivation of all the goals of one system discharges a smaller
target of any system with stronger closure requirements. -/
theorem Generates.transfer {R : Projection} (h : P.Generates Q a b p)
    (sim : ∀ y, P.Closed R c d y → P.Closed Q a b y) (le : app P.pr p ≤ app P.pr q) :
    P.Generates R c d q := fun y hy => (h y (sim y hy)).trans le

end Hstar.Observation.Completion.Projection
