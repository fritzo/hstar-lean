module

public import Hstar.ExactCallbacks
import Hstar.Head.Readback

/-!
# Successful finite callbacks suffice for A

Only preservation of nonbottom observations is needed, rather than an
order bound on each callback's whole output. Every context of a Church
pair has a closed callback representative; finite Böhm approximation then
transports one correlated witness through that context.
-/

@[expose] public section

set_option maxRecDepth 2000

namespace Hstar.Observation

namespace Context

theorem represent (c : Context) : ∃ k : Behavior, ∀ x, Behavior.app k x = c.act x := by
  induction c with
  | hole => exact ⟨Algebra.denote .identity, Behavior.identity_apply⟩
  | appLeft c t ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨Algebra.comp (Behavior.evalAt (Behavior.ofCode t)) k, ?_⟩
    intro x
    rw [Behavior.comp_apply, Behavior.evalAt_apply, hk]
    rfl
  | appRight t c ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨Algebra.comp (Behavior.ofCode t) k, ?_⟩
    intro x
    rw [Behavior.comp_apply, hk]
    rfl

theorem pair_callback (c : Context) : ∃ f : Behavior, ∀ r s,
    Behavior.app (Behavior.app f r) s = c.act (Algebra.pair r s) := by
  obtain ⟨k, hk⟩ := c.represent
  refine ⟨Algebra.comp (Behavior.app (Algebra.denote .b) k) (Algebra.denote .pair), ?_⟩
  intro r s
  rw [Behavior.comp_apply]
  change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .b) k)
    (Algebra.app (Algebra.denote .pair) r)) s = _
  rw [Algebra.b_apply]
  exact hk (Algebra.pair r s)

theorem bohm_ne_bot {f : Behavior} (c : Context) (h : c.act f ≠ ⊥) :
    ∃ b : Bohm 0, b.denote Fin.elim0 ≤ f ∧ c.act (b.denote Fin.elim0) ≠ ⊥ := by
  by_contra! hh
  apply h
  apply le_antisymm ?_ _root_.bot_le
  exact c.act_le_of_bohm (fun b hb => (hh b hb).le)

end Context

namespace Behavior

theorem le_of_context_ne_bot {f g : Behavior}
    (h : ∀ c : Context, c.act f ≠ ⊥ → c.act g ≠ ⊥) : f ≤ g := by
  induction f using Quotient.inductionOn with | h f
  induction g using Quotient.inductionOn with | h g
  change Less f g
  intro c hc
  have hf : c.act (ofCode f) ≠ ⊥ := by
    rw [Context.act_ofCode]
    exact (converges_iff_ne_bot _).mp hc
  have hg := h c hf
  change c.act (ofCode g) ≠ ⊥ at hg
  rw [Context.act_ofCode] at hg
  exact (converges_iff_ne_bot _).mpr hg

def NormalCallbackMayReconstruction : Prop := ∀ b : Bohm 2,
  ∀ r s : Behavior, Algebra.Admissible r s → b.denote (pairEnv r s) ≠ ⊥ →
    ∃ p : PairData, GeneratedPair p ∧ b.denote (pairEnv p.1 p.2) ≠ ⊥

theorem callback_may_extension (h : NormalCallbackMayReconstruction) (f r s : Behavior)
    (hadm : Algebra.Admissible r s) (hobs : app (app f r) s ≠ ⊥) :
    ∃ p : PairData, GeneratedPair p ∧ app (app f p.1) p.2 ≠ ⊥ := by
  induction r using Quotient.inductionOn with | h r
  induction s using Quotient.inductionOn with | h sec
  let c : Context := .appLeft (.appLeft .hole r) sec
  obtain ⟨b, hb, hpos⟩ := c.bohm_ne_bot (f := f) hobs
  have hp : (b.etaBody 2).denote (pairEnv (ofCode r) (ofCode sec)) ≠ ⊥ := by
    rw [Bohm.denote_etaBody]
    exact hpos
  obtain ⟨p, hgen, hp⟩ := h (b.etaBody 2) (ofCode r) (ofCode sec) hadm hp
  rw [Bohm.denote_etaBody] at hp
  change app (app (b.denote Fin.elim0) p.1) p.2 ≠ ⊥ at hp
  refine ⟨p, hgen, ?_⟩
  intro hz
  apply hp
  exact ((app_mono (app_mono hb le_rfl) le_rfl).trans_eq hz).antisymm _root_.bot_le

theorem normal_callback_may_complete (h : NormalCallbackMayReconstruction)
    (r s : Behavior) (hadm : Algebra.Admissible r s) : Algebra.pair r s ≤ generatedPairs := by
  apply le_of_context_ne_bot
  intro c hobs
  obtain ⟨f, hf⟩ := c.pair_callback
  have hh : app (app f r) s ≠ ⊥ := by rwa [hf]
  obtain ⟨p, hp, hh⟩ := callback_may_extension h f r s hadm hh
  rw [hf] at hh
  intro hz
  apply hh
  exact ((c.act_mono hp.le_generatedPairs).trans_eq hz).antisymm _root_.bot_le

/-- This nonbottom-only reconstruction is equivalent to full original completeness. -/
theorem normal_callback_may_iff : NormalCallbackMayReconstruction ↔
    ∀ r s : Behavior, Algebra.Admissible r s → Algebra.pair r s ≤ generatedPairs := by
  constructor
  · exact normal_callback_may_complete
  · intro h b r s hadm hobs
    classical
    by_contra! hn
    have hb : app generatedPairs (normalCallback b) ≤ ⊥ :=
      (generatedPairs_apply_le_iff_generated _ _).mpr (fun p hp => by
        rw [normalCallback_apply]
        exact (hn p hp).le)
    have hh := app_mono (h r s hadm) (le_rfl : normalCallback b ≤ _)
    rw [pair_apply, normalCallback_apply] at hh
    exact hobs ((hh.trans hb).antisymm _root_.bot_le)

theorem normal_callback_may_of_exact
    (h : ∀ b : Bohm 2, ExactMayCovered (fun r s => b.denote (pairEnv r s))) :
    NormalCallbackMayReconstruction := by
  intro b r s hadm hobs
  obtain ⟨p, hp, _, hh⟩ := h b r s hadm hobs
  exact ⟨p, hp, hh⟩

end Behavior

theorem Completion.ADefinable_of_exact_callbacks
    (h : ∀ b : Bohm 2, Behavior.ExactMayCovered (fun r s => b.denote (Behavior.pairEnv r s))) :
    Completion.ADefinable :=
  Completion.ADefinable_of_generated_complete
    (Behavior.normal_callback_may_complete (Behavior.normal_callback_may_of_exact h))

end Hstar.Observation
