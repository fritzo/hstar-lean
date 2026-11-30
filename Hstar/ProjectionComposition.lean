module

public import Hstar.Eta.Projections
import Hstar.DeflationJoin
import Hstar.Mask.Rank
import Mathlib.Order.RelClasses

/-! Effective composition and observation constants for finite eta projections. -/

@[expose] public section

namespace Hstar

open Observation (Behavior)

def EtaProjection.compose : EtaProjection → EtaProjection → EtaProjection
  | .bot, _ => .bot
  | .identity, q => q
  | .join a b, q => .join (compose a q) (compose b q)
  | .arrow _ _, .bot => .bot
  | .arrow a b, .identity => .arrow a b
  | .arrow a b, .join c d => .join (compose (.arrow a b) c) (compose (.arrow a b) d)
  | .arrow a b, .arrow c d => .arrow (compose c a) (compose b d)
termination_by p q => sizeOf p + sizeOf q
decreasing_by all_goals simp_wf; omega

theorem EtaProjection.strict (p : EtaProjection) : Observation.Behavior.app p.denote ⊥ = ⊥ := by
  apply le_antisymm
  · simpa only [Observation.Behavior.identity_apply] using
      Observation.Behavior.app_mono (Observation.Behavior.EtaProjection_le_identity p)
        (le_rfl : (⊥ : Behavior) ≤ ⊥)
  · exact _root_.bot_le

theorem EtaProjection.denote_compose (p q : EtaProjection) :
    (p.compose q).denote = Algebra.comp p.denote q.denote :=
  match p, q with
  | .bot, _ => by
    rw [compose]
    apply Observation.Behavior.ext
    intro x
    rw [Observation.Behavior.comp_apply]
    simp only [EtaProjection.denote, Observation.Behavior.bot_apply]
  | .identity, q => by
    rw [compose]
    exact (Algebra.identity_comp q.denote).symm
  | .join a b, q => by
    rw [compose]
    change (a.compose q).denote ⊔ (b.compose q).denote = _
    rw [denote_compose a q, denote_compose b q]
    apply Observation.Behavior.ext
    intro x
    rw [Observation.Behavior.sup_app, Observation.Behavior.comp_apply,
      Observation.Behavior.comp_apply, Observation.Behavior.comp_apply]
    exact (Observation.Behavior.sup_app _ _ _).symm
  | .arrow a b, .bot => by
    rw [compose]
    apply Observation.Behavior.ext
    intro x
    rw [Observation.Behavior.comp_apply]
    simp only [EtaProjection.denote, Observation.Behavior.bot_apply]
    exact (EtaProjection.strict (.arrow a b)).symm
  | .arrow a b, .identity => by
    rw [compose]
    exact (Algebra.comp_identity _).symm
  | .arrow a b, .join c d => by
    rw [compose]
    change ((.arrow a b : EtaProjection).compose c).denote ⊔
      ((.arrow a b : EtaProjection).compose d).denote = _
    rw [denote_compose (.arrow a b) c, denote_compose (.arrow a b) d]
    apply Observation.Behavior.ext
    intro x
    simp only [Observation.Behavior.sup_app, Observation.Behavior.comp_apply,
      EtaProjection.denote]
    exact (Observation.Behavior.EtaProjection_preservesJoin (.arrow a b) _ _).symm
  | .arrow a b, .arrow c d => by
    rw [compose]
    change Observation.Behavior.projectionArrow (c.compose a).denote (b.compose d).denote = _
    rw [denote_compose c a, denote_compose b d]
    exact (Observation.Behavior.projectionArrow_comp _ _ _ _).symm
termination_by sizeOf p + sizeOf q
decreasing_by all_goals simp_wf; omega

def EtaProjection.topFlag : EtaProjection → Bool
  | .bot => false
  | .identity => true
  | .join a b => a.topFlag || b.topFlag
  | .arrow _ b => b.topFlag

theorem EtaProjection.top_value (p : EtaProjection) :
    Observation.Behavior.app p.denote ⊤ = if p.topFlag then ⊤ else ⊥ := by
  induction p with
  | bot => exact Observation.Behavior.bot_apply _
  | identity => exact Observation.Behavior.identity_apply _
  | join a b ha hb =>
    change Observation.Behavior.app (a.denote ⊔ b.denote) ⊤ = _
    rw [Observation.Behavior.sup_app, ha, hb]
    cases ha : a.topFlag <;> cases hb : b.topFlag <;> simp [EtaProjection.topFlag, ha, hb]
  | arrow a b _ hb =>
    apply Observation.Behavior.ext
    intro x
    change Observation.Behavior.app (Observation.Behavior.app
        (Observation.Behavior.projectionArrow a.denote b.denote) ⊤) x = _
    rw [Observation.Behavior.projectionArrow_apply, Observation.Behavior.top_apply, hb]
    cases hb : b.topFlag <;> simp [EtaProjection.topFlag, hb, Observation.Behavior.bot_apply,
      Observation.Behavior.top_apply]

end Hstar
