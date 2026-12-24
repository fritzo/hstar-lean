module

public import Hstar.KappaDomain.ObsCompletion
import Hstar.KappaDomain.ObsOrder

/-!
# Duplication across a union of contextual profiles

Closing under all observers makes application distribute over unions
in the argument position too. A union can therefore supply different
selectors to two uses of an argument.
-/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard.ObsCompletion

open SkjlTerm ObsQuot

universe u

variable {K : KappaCard.{u}} {M : K.Assignment}

theorem appC_sup_right (f x y : ObsCompletion M) :
    appC f (x ⊔ y) = appC f x ⊔ appC f y := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨a, b, ha, hb, rfl⟩
    obtain ⟨u, rfl⟩ := ofTerm_surjective a
    obtain ⟨v, rfl⟩ := ofTerm_surjective b
    rw [appO_ofTerm]
    intro t ht
    let c : Context M := .app (.const t) (.app (.const u) .hole)
    have step (z : ObsCompletion M) (hz : c.bracketAbs ∈ z.carrier) :
        t ∈ (appC f z).carrier := by
      obtain ⟨d, hd, hle⟩ := z.covered hz
      obtain ⟨w, rfl⟩ := ofTerm_surjective d
      have hh : embed (appO (ofTerm u) (ofTerm w)) ≤ appC f z :=
        (appC_embed _ _).ge.trans (appC_mono ha hle)
      rw [appO_ofTerm] at hh
      apply hh
      change (SkjlTerm.app c.bracketAbs w).converges at hd
      rw [converges, Context.bracketAbs_spec] at hd
      exact hd
    have h : c.bracketAbs ∈ (x ⊔ y).carrier := by
      apply hb
      change (SkjlTerm.app c.bracketAbs v).converges
      rw [converges, Context.bracketAbs_spec]
      exact ht
    exact mem_sup.mpr ((mem_sup.mp h).imp (step x) (step y))
  · exact sup_le (appC_mono le_rfl le_sup_left) (appC_mono le_rfl le_sup_right)

/-- Observe the second selector after one discarded argument. -/
def mixedTest : SkjlTerm M :=
  Context.bracketAbs (.app (.app (.app .hole (.const bot)) (.const bot)) (.const I))

lemma mixedTest_iff (t : SkjlTerm M) :
    mixedTest ∈ (interpret t).carrier ↔
      K.appE (K.appE (K.appE t.denote ⊥) ⊥) K.combI_E ≠ ⊥ := by
  change K.appE (mixedTest : SkjlTerm M).denote t.denote ≠ ⊥ ↔ _
  rw [mixedTest, Context.eval_bracketAbs]
  simp only [Context.eval, denote_bot, denote_I]

theorem mixed_not_diagonal :
    ¬ interpret (SkjlTerm.app k F : SkjlTerm M) ≤
      interpret (.app k k) ⊔ interpret (.app F F) := by
  intro h
  have hm : mixedTest ∈ (interpret (SkjlTerm.app k F : SkjlTerm M)).carrier := by
    rw [mixedTest_iff, denote_app, denote_F, denote, K.appE_combK, K.appE_combF]
    exact I_ne_bot _
  have hh := mem_sup.mp (h hm)
  simp only [mixedTest_iff, denote_app, denote_F, show (k : SkjlTerm M).denote = K.combK_E from rfl,
    K.appE_combK, K.appE_combF, K.appE_bot, ne_eq, not_true_eq_false, or_self] at hh

/-- S is correct on embedded arguments. Its equation fails at the union
of the two selector profiles for the lower-approximation application. -/
theorem S_fails_on_union :
    let x := interpret (k : SkjlTerm M) ⊔ interpret F
    appC (appC (appC (interpret s) (interpret I)) (interpret I)) x ≠
      appC (appC (interpret I) x) (appC (interpret I) x) := by
  dsimp only
  intro h
  apply mixed_not_diagonal (M := M)
  have idE (a : SkjlTerm M) : appC (interpret I) (interpret a) = interpret a := by
    rw [interpret, interpret, appC_embed, appO_I]
  have dupE (a : SkjlTerm M) :
      appC (appC (appC (interpret s) (interpret I)) (interpret I)) (interpret a) =
        interpret (.app a a) := by
    simp only [interpret, appC_embed, appO_S, appO_I]
    rw [appO_ofTerm]
  rw [appC_sup_right, dupE, dupE, appC_sup_right, idE, idE] at h
  rw [h, ← interpret_app]
  exact appC_mono le_sup_left le_sup_right

end Hstar.KappaDomain.KappaCard.ObsCompletion
