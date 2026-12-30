module

public import Hstar.Oracle.SamplingProjection
import Hstar.Oracle.KernelPower
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedClosure

/-! # A single coverage equation for induction on zero sets

The comparison uses an arbitrary operator on predicates. It suffices that the
operator respects agreement of zero sets on the chosen points. The points
need neither distinct names nor an enumeration.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
open Generation
local notation "BOT" => embed (⊥ : Behavior)
local notation "DIV" => embed Behavior.div
local notation "B" => embed (Algebra.denote Term.b)
local notation "K" => embed (Algebra.denote Term.k)
local notation "V" => embed (Algebra.denote Term.closure)

namespace Normalizes
variable {α : Type} {x : α → Completion} {n : Completion}

theorem at_point (h : Normalizes x n) (p : Completion) (i : α) :
    app (app n p) (x i) = BOT ↔ app p (x i) = BOT := by
  change i ∈ zerosOn x (app n p) ↔ i ∈ zerosOn x p
  rw [h.preserves]

theorem app_order (h : Normalizes x n) (p q : Completion) :
    app n q ≤ app n p ↔ ∀ i, app p (x i) = BOT → app q (x i) = BOT :=
  (h.order q p).trans ⟨fun k i => @k i, fun k _ => k _⟩

/-- Evaluate the least closed predicate above the normalized input at the seed. -/
def scan (n f z : Completion) :=
  comp (app box z) (comp (app V (comp n f)) n)

theorem scan_at (n f z p : Completion) :
    app (scan n f z) p = app (app (app V (comp n f)) (app n p)) z := by
  rw [scan, comp_apply, comp_apply, box_at]

def Covers (n f z : Completion) := n ≤ comp (comp n K) (scan n f z)

theorem covers_iff (h : Normalizes x n) (f z : Completion) :
    Covers n f z ↔ ∀ p, app (scan n f z) p = BOT → ∀ i, app p (x i) = BOT := by
  constructor
  · intro u p e i
    have w := app_mono (show n ≤ _ from u) (le_refl p)
    rw [comp_apply, comp_apply, h.app_order] at w
    exact w i ((k_apply _ _).trans e)
  intro u
  apply le_of_app_le
  intro p
  rw [comp_apply, comp_apply, h.app_order]
  intro i e
  exact u p ((k_apply _ _).symm.trans e) i

/-- For a pointwise restriction this is the same comparison, with
normalization on the right only. -/
theorem covers_iff_restrict (h : Normalizes x n) {r : Completion}
    (g : Samples.Restriction r) (d : ∀ y, Samples.Domain r y ↔ ∃ i, x i = y)
    (f z : Completion) :
    Covers n f z ↔ r ≤ comp r (comp K (comp DIV (scan n f z))) := by
  rw [h.covers_iff]
  constructor
  · intro u
    apply le_of_app_le
    intro p
    rw [comp_apply, g ..]
    rintro y hy
    obtain ⟨i, rfl⟩ := (d _).mp hy
    rw [comp_apply, comp_apply, k_apply, Kernel.implies]
    exact fun e => u p e i
  intro u p e i
  have k := app_mono u (le_refl p)
  rw [comp_apply, g ..] at k
  have t := k _ ((d _).mpr ⟨i, rfl⟩)
  rw [comp_apply, comp_apply, k_apply, Kernel.implies] at t
  exact t e

/-- The step is preservation of zeros by one application of the operator. -/
def Inducts (x : α → Completion) (f z : Completion) :=
  ∀ p, app p z = BOT → (∀ i, app p (x i) = BOT → app (app f p) (x i) = BOT) →
    ∀ i, app p (x i) = BOT

variable {f z : Completion}

theorem covers (h : Normalizes x n) (u : Inducts x f z) : Covers n f z := by
  rw [h.covers_iff]
  intro p hz i
  let w := app (app V (comp n f)) (app n p)
  have k : app n (app f w) ≤ w := by
    rw [← comp_apply]
    exact map_closure_le _ _
  have step (j : α) (e : app w (x j) = BOT) : app (app f w) (x j) = BOT :=
    (h.at_point _ _).mp (le_antisymm ((app_mono k le_rfl).trans e.le) (embed_bot_le _))
  rw [scan_at] at hz
  have l : app n p ≤ w := le_closure _ _
  exact (h.at_point _ _).mp
    (le_antisymm ((app_mono l le_rfl).trans (u w hz step i).le) (embed_bot_le _))

theorem covers_iff_inducts (h : Normalizes x n) (i : α)
    (e : comp (comp n f) n = comp n f) : Covers n f (x i) ↔ Inducts x f (x i) := by
  refine ⟨fun u p hz hs => ?_, h.covers⟩
  have pre : app (comp n f) (app n p) ≤ app n p := by
    rw [← comp_apply, e, comp_apply, h.app_order]
    exact hs
  apply (h.covers_iff ..).mp u p
  rw [scan_at, closure_fixed pre, h.at_point]
  exact hz

/-- Precomposition respects zero sets whenever the action preserves the points. -/
theorem absorb_shift (h : Normalizes x n) {s : Completion} (step : α → α)
    (e : ∀ i, app s (x i) = x (step i)) :
    comp (comp n (Orbit.shift s)) n = comp n (Orbit.shift s) := by
  apply ext_app
  intro p
  rw [comp_apply, comp_apply, comp_apply, h.eq]
  ext i
  change app (app (Orbit.shift s) (app n p)) (x i) = BOT ↔
    app (app (Orbit.shift s) p) (x i) = BOT
  rw [Orbit.shift_at, Orbit.shift_at, e, h.at_point]

theorem orbit_covers {s : Completion} (h : Normalizes (run z s) n) :
    Covers n (Orbit.shift s) z := by
  apply h.covers
  intro p hz hs i
  induction i with
  | zero => exact hz
  | succ i ih => exact (Orbit.shift_at s p _).symm.trans (hs i ih)

end Normalizes

namespace Samples
variable {α : Type} {r : Completion} {x : α → Completion}

/-- Normalize a predicate by treating all nonzero results alike on the domain. -/
def normalize (r : Completion) := comp r (app B DIV)

theorem normalize_at {y : Completion} (u : Domain r y) (p : Completion) :
    app (app (normalize r) p) y = app DIV (app p y) := by
  rw [normalize, comp_apply, domain_iff.mp u]
  exact comp_apply DIV p y

theorem Restriction.normalizes (h : Restriction r)
    (u : ∀ y, Domain r y ↔ ∃ i, x i = y) : Normalizes x (normalize r) := by
  constructor
  · intro p
    ext i
    change app (app (normalize r) p) (x i) = BOT ↔ _
    rw [normalize_at ((u _).mpr ⟨i,rfl⟩), Kernel.normalize_zero]
    rfl
  intro p q
  change app (comp r (app B DIV)) p ≤ app (comp r (app B DIV)) q ↔ _
  rw [comp_apply, comp_apply]
  change app r (comp DIV p) ≤ app r (comp DIV q) ↔ _
  rw [h ..]
  simp only [u, comp_apply, Kernel.implies, Kernel.normalize_zero]
  exact ⟨fun k i => k _ ⟨i,rfl⟩, by rintro k _ ⟨i,rfl⟩; exact @k i⟩

end Samples
end Hstar.Observation.Completion
