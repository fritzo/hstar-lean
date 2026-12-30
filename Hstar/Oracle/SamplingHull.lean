module

public import Hstar.Oracle.SamplingPeel
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.Callback

/-! # A finite closure operator for pointwise restrictions
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
open Generation
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
namespace Samples

namespace Deflation
open DataTerms

local notation "B" => embed (Algebra.denote Term.b)
local notation "W" => embed (Algebra.denote Term.w)
local notation "V" => embed (Algebra.denote Term.closure)

def step := comp (app B W) (Orbit.shift pad)
def hull := app V step

theorem step_at (p : Completion) : app step p = peel p := by
  apply ext_app
  intro f
  rw [step,peel,comp_apply,comp_apply,comp_apply]
  change app (comp W (app (Orbit.shift pad) p)) f = _
  rw [comp_apply,Orbit.shift_at]

variable {p q : Completion}

theorem least (e : q ≤ I) (h : Restriction q) :
    app hull p ≤ q ↔ p ≤ q := by
  exact ⟨fun u => (le_closure step p).trans u,fun u =>
    closure_le u ((step_at q).le.trans ((peel_iff e).mpr h))⟩

theorem inside (d : p ≤ I) : app hull p ≤ I := (least le_rfl all).mpr d

theorem restrict (d : p ≤ I) : Restriction (app hull p) := by
  apply (peel_iff (inside d)).mp
  rw [← step_at]
  exact map_closure_le step p

theorem fixed (d : p ≤ I) : app hull p = p ↔ Restriction p := by
  refine ⟨fun h => h ▸ restrict d,fun u => ?_⟩
  exact le_antisymm ((least d u).mpr le_rfl) (le_closure step p)

def Arrows (p : Completion) :=
  {v : EtaProjection × EtaProjection // v.2.topFlag = true ∧ piece (.arrow v.1 v.2) ≤ p}

def input (p : Completion) (v : Arrows p) := sample v.val.1

theorem covers (d : p ≤ I) (a b : EtaProjection)
    (e : b.topFlag = true) (u : piece (.arrow a b) ≤ p) : sample a ≤ app hull p :=
  expose ((peel_iff (inside d)).mpr (restrict d)) a b e (u.trans (le_closure step p))

theorem image (d : p ≤ I) : app hull p = ⨆ v, input p v := by
  have m : ∀ a, peel (sample a) = sample a := by
    intro a
    apply ext_app
    intro f
    apply ext_app
    intro x
    rw [peel_at,atSample,pad_at,k_apply,atSample]
  apply le_antisymm
  · apply closure_le
    · exact below d fun a b e w => le_iSup (input p) ⟨(a,b),e,w⟩
    rw [step_at]
    apply le_of_app_le
    intro f
    apply le_of_app_le
    intro x
    simp only [peel_at,iSup_app_left]
    apply iSup_mono
    intro v
    rw [← peel_at,show peel (input p v) = input p v from m _]
  exact iSup_le fun v => covers d _ _ v.property.1 v.property.2

theorem order (d : p ≤ I) (f g : Completion) :
    app (app hull p) f ≤ app (app hull p) g ↔
      ∀ a (b : EtaProjection), b.topFlag = true → piece (.arrow a b) ≤ p →
        comp f (piece a) ≤ comp g (piece a) := by
  constructor
  · intro h a b hb u
    apply le_of_app_le
    intro x
    rw [comp_apply,comp_apply]
    exact Reads.atPoint (read (inside d) (covers d a b hb u) x) h
  intro h
  apply le_of_app_le
  intro x
  conv_lhs => rw [image d,iSup_app_left,iSup_app_left]
  apply iSup_le
  intro v
  obtain ⟨⟨a,b⟩,hb,u⟩ := v
  change app (app (sample a) f) x ≤ _
  have k := app_mono (h a b hb u) (le_refl x)
  rw [comp_apply,comp_apply,← atSample,← atSample] at k
  exact k.trans (app_mono (app_mono (covers d a b hb u) le_rfl) le_rfl)

local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

def padTerm := Term.b ▹ Term.k
def hullTerm := Term.closure ▹ ((Term.b ▹ Term.w) ◆ shift padTerm)

theorem hull_exact : value hullTerm = hull := by
  simp only [hullTerm,shift,padTerm,value_app,value_comp]
  rfl

theorem program (t : Term) (d : value t ≤ I) :
    Restriction (value t) ↔ value (t ◆ padTerm) ≤ value (padTerm ◆ t) := by
  rw [restriction_iff d,value_comp,value_comp,padTerm,value_app]
  rfl

end Deflation

end Samples

end Hstar.Observation.Completion
