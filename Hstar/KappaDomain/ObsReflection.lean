module

public import Hstar.KappaDomain.ObsProbe
public import Hstar.KappaDomain.ObsQuot
import Hstar.KappaDomain.ExtOrder
import Hstar.KappaDomain.ObsFixed

/-!
# Reflection at the proposed bound Y J

Duplication reflecting bottom uses no assumption about the proposed top.
For the remaining nine implications a single assignment gives witnesses
against substituting Y J for the greatest graph.
-/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard

universe u

open SkjlTerm ObsQuot

variable {K : KappaCard.{u}} {M : K.Assignment}

theorem ObsQuot.w_reflect_bot {x : ObsQuot M} (h : appO (ofTerm W) x ≤ ⊥) : x ≤ ⊥ := by
  obtain ⟨t, rfl⟩ := ofTerm_surjective x
  rw [appO_ofTerm, le_bot_iff, ofTerm_eq_bot, denote_app, denote_W] at h
  exact ((ofTerm_eq_bot t).mpr (le_bot_iff.mp (KappaCard.w_reflect_bot h.le))).le

namespace Probe

variable (K : KappaCard.{u})

abbrev Q := ObsQuot (model K)

noncomputable def bound : Q K := ofTerm cap

noncomputable def constant : T K := .app k cap

theorem constant_apply (x : K.ExtDomain) :
    K.appE (constant K).denote x = K.joinFixE := by
  rw [constant, denote_app, denote_cap]
  exact K.appE_combK _ _

theorem top_reflection_fails :
    ∃ f : Q K, bound K ≤ appO f ⊥ ∧ ¬ bound K ≤ f := by
  refine ⟨ofTerm (constant K), ?_, cap_not_constant K⟩
  rw [← ofTerm_bot, appO_ofTerm]
  exact (sound (by rw [denote_app, constant_apply, denote_cap]; rfl)).le

theorem read_nonzero : ¬ ofTerm (read K) ≤ ⊥ := by
  intro h
  have he := (ofTerm_eq_bot _).mp (le_bot_iff.mp h)
  rw [denote_read] at he
  have ht := test_top K
  rw [he, K.appE_bot] at ht
  exact point_ne_bot K ht.symm

theorem bot_reflection_fails :
    ∃ f : Q K, appO f (bound K) ≤ ⊥ ∧ ¬ f ≤ ⊥ := by
  refine ⟨ofTerm (read K), ?_, read_nonzero K⟩
  rw [bound, appO_ofTerm, le_bot_iff, ofTerm_eq_bot, denote_app, denote_read, denote_cap]
  exact test_cap K

theorem w_top_fails :
    ∃ f : Q K, bound K ≤ appO (ofTerm W) f ∧ ¬ bound K ≤ f := by
  refine ⟨ofTerm (constant K), ?_, cap_not_constant K⟩
  rw [bound, appO_ofTerm]
  apply Eq.le
  apply sound
  apply K.extE
  intro x
  rw [denote_app, denote_W, K.appE_combW, constant_apply, denote_cap]
  rfl

theorem subs_top_fails :
    ∃ f g : Q K, bound K ≤ appO (appO (ofTerm s) f) g ∧ appO g ⊥ ≤ ⊥ ∧ ¬ bound K ≤ f := by
  refine ⟨ofTerm (constant K), ofTerm I, ?_, ?_, cap_not_constant K⟩
  · rw [bound, appO_ofTerm, appO_ofTerm]
    apply Eq.le
    apply sound
    apply K.extE
    intro x
    change _ = K.appE (K.subsE (constant K).denote (I : T K).denote) x
    rw [K.appE_combS, constant_apply, denote_I, K.appE_combI, denote_cap]
    rfl
  · rw [← ofTerm_bot, appO_ofTerm]
    exact (sound (by rw [denote_app, denote_I, K.appE_combI])).le

theorem compose_bot_fails :
    ∃ f g : Q K, appO (appO (ofTerm B) f) g ≤ ⊥ ∧ bound K ≤ appO g (bound K) ∧ ¬ f ≤ ⊥ := by
  refine ⟨ofTerm (read K), ofTerm (constant K), ?_, ?_, read_nonzero K⟩
  · rw [appO_ofTerm, appO_ofTerm, le_bot_iff, ofTerm_eq_bot, denote_app, denote_app, denote_B]
    apply K.extE
    intro x
    change K.appE (K.composeE _ _) x = _
    rw [K.appE_combB, constant_apply, denote_read, test_cap, K.appE_bot]
  · rw [bound, appO_ofTerm]
    exact (sound (by rw [denote_app, constant_apply, denote_cap]; rfl)).le

def hold : T K := .app k (read K)

theorem hold_apply (x : K.ExtDomain) : K.appE (hold K).denote x = test K := by
  rw [hold, denote_app, denote_read]
  exact K.appE_combK _ _

theorem hold_nonzero : ¬ ofTerm (hold K) ≤ ⊥ := by
  intro h
  apply read_nonzero K
  have he := (ofTerm_eq_bot _).mp (le_bot_iff.mp h)
  have ht := hold_apply K ⊥
  rw [he, K.appE_bot] at ht
  rw [le_bot_iff, ofTerm_eq_bot, denote_read, ht]

theorem subs_bot_fails :
    ∃ f g : Q K, appO (appO (ofTerm s) f) g ≤ ⊥ ∧ bound K ≤ appO g (bound K) ∧ ¬ f ≤ ⊥ := by
  refine ⟨ofTerm (hold K), ofTerm (constant K), ?_, ?_, hold_nonzero K⟩
  · rw [appO_ofTerm, appO_ofTerm, le_bot_iff, ofTerm_eq_bot]
    apply K.extE
    intro x
    change K.appE (K.subsE (hold K).denote (constant K).denote) x = _
    rw [K.appE_combS, hold_apply, constant_apply, test_cap, K.appE_bot]
  · rw [bound, appO_ofTerm]
    exact (sound (by rw [denote_app, constant_apply, denote_cap]; rfl)).le

theorem tran_bot_fails :
    ∃ f : Q K, appO (appO (ofTerm C) f) (bound K) ≤ ⊥ ∧ ¬ f ≤ ⊥ := by
  refine ⟨ofTerm (hold K), ?_, hold_nonzero K⟩
  rw [bound, appO_ofTerm, appO_ofTerm, le_bot_iff, ofTerm_eq_bot, denote_app, denote_app, denote_C]
  apply K.extE
  intro x
  change K.appE (K.tranE _ _) x = _
  rw [K.appE_combC, hold_apply, denote_cap, K.appE_bot]
  exact test_cap K

theorem tran_top_fails :
    ∃ f : Q K, bound K ≤ appO (appO (ofTerm C) f) ⊥ ∧ ¬ bound K ≤ f := by
  let f : T K := .app (.app B k) cap
  have hf (x) : K.appE f.denote x = K.appE K.combK_E (K.appE K.joinFixE x) := by
    unfold f
    rw [denote_app, denote_app, denote_B, denote_cap]
    exact K.appE_combB _ _ _
  refine ⟨ofTerm f, ?_, ?_⟩
  · rw [bound, ← ofTerm_bot, appO_ofTerm, appO_ofTerm]
    apply Eq.le
    apply sound
    rw [denote_app, denote_app, denote_C]
    apply K.extE
    intro x
    change _ = K.appE (K.tranE _ _) x
    rw [K.appE_combC, hf, K.appE_combK, denote_cap]
    rfl
  · intro h
    have hh := appO_mono h (le_refl (ofTerm (bot : T K)))
    rw [bound, appO_ofTerm, appO_ofTerm] at hh
    have he : (SkjlTerm.app (cap : T K) bot).denote = (cap : T K).denote := by
      rw [denote_app, denote_bot, denote_cap, K.appE_joinFix, sup_bot_eq]
    have hg : (SkjlTerm.app f bot).denote = (constant K).denote := by
      rw [denote_app, hf, denote_bot, joinFixE, K.appE_joinFix, sup_bot_eq, constant,
        denote_app, denote_cap]
      rfl
    rw [sound he, sound hg] at hh
    exact cap_not_constant K hh

local notation "TOP" => Top.top

theorem compose_top_fails :
    ∃ f g : Q K, bound K ≤ appO (appO (ofTerm B) f) g ∧ appO g ⊥ ≤ ⊥ ∧ ¬ bound K ≤ f := by
  let f : T K := Context.bracketAbs (.app (.const cap) (.app .hole (.const bot)))
  have hf (x) : K.appE f.denote x = K.appE K.joinFixE (K.appE x ⊥) := by
    unfold f
    rw [Context.eval_bracketAbs]
    simp only [Context.eval, denote_cap, denote_bot, joinFixE]
  refine ⟨ofTerm f, ofTerm k, ?_, ?_, ?_⟩
  · rw [bound, appO_ofTerm, appO_ofTerm]
    apply Eq.le
    apply sound
    rw [denote_app, denote_app, denote_B]
    apply K.extE
    intro x
    change _ = K.appE (K.composeE f.denote K.combK_E) x
    rw [K.appE_combB, hf, K.appE_combK, denote_cap]
    rfl
  · rw [← ofTerm_bot, appO_ofTerm, ofTerm_bot, le_bot_iff, ofTerm_eq_bot, denote_app, denote_bot]
    apply K.extE
    intro x
    exact (K.appE_combK _ _).trans (K.appE_bot _).symm
  · intro h
    let z : T K := .app (.app C I) (greatest K)
    have hz (x) : K.appE z.denote x = K.appE x TOP := by
      unfold z
      rw [denote_app, denote_app, denote_C, denote_I, denote_greatest]
      exact (K.appE_combC _ _ _).trans (by rw [K.appE_combI])
    have hh := appO_mono (appO_mono h (le_refl (ofTerm z))) (le_refl (ofTerm I))
    rw [bound, appO_ofTerm, appO_ofTerm, appO_ofTerm, appO_ofTerm] at hh
    apply greatest_not_le_cap K
    refine le_trans (sound ?_).le (hh.trans (sound ?_).le)
    · rw [denote_greatest, denote_app, denote_app, denote_I, denote_cap, K.appE_joinFix,
        K.appE_sup, hz, K.appE_combI, sup_top_eq]
    · have hi := K.identity_le_joinFixE
      unfold joinFixE at hi
      rw [denote_app, denote_app, hf, hz, K.appE_bot, denote_I, joinFixE,
        K.appE_joinFix, sup_bot_eq, K.appE_joinFix, sup_eq_left.mpr hi, denote_cap]

end Probe

end Hstar.KappaDomain.KappaCard
