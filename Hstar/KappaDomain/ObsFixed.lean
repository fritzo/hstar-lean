module

public import Hstar.KappaDomain.ObsProbe
public import Hstar.KappaDomain.ObsCompletion
import Hstar.KappaDomain.ExtOrder

/-!
# Definable fixed points and failure of the two-extremes rule

Only the singleton test is supplied by the carrier. The alternate fixed
point operator is a finite expression built using the ordinary Curry term.
-/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard.Probe

open SkjlTerm ObsQuot ObsCompletion

universe u

variable (K : KappaCard.{u})

local notation "TOP" => Top.top

theorem greatest_is_top (x : ObsQuot (model K)) : x ≤ ofTerm (greatest K) := by
  obtain ⟨t, rfl⟩ := ofTerm_surjective x
  exact ofTerm_le.mpr (transfer (by rw [denote_greatest]; exact le_top))

theorem greatest_not_le_cap : ¬ ofTerm (greatest K) ≤ ofTerm cap := by
  intro h
  have ht := (ofTerm_le.mp h).context (.app (.const (read K)) .hole)
  simp only [Context.plug, converges, denote_app, denote_read, denote_cap, denote_greatest,
    test_top] at ht
  exact ht (point_ne_bot K) (test_cap K)

theorem cap_not_top : interpret (cap : T K) ≠ TOP := fun h =>
  greatest_not_le_cap K (embed_le_iff.mp (h.ge.trans' le_top))

theorem cap_not_constant : ¬ ofTerm (cap : T K) ≤ ofTerm (.app k cap) := by
  intro h
  have ht := (ofTerm_le.mp h).context (.app (.const (read K))
    (.app .hole (.const (greatest K))))
  simp only [Context.plug, converges, denote_app, denote_read, denote_cap, denote_greatest,
    show (k : T K).denote = K.combK_E from rfl, K.appE_combK, K.appE_joinFix, sup_top_eq,
    test_top] at ht
  exact ht (point_ne_bot K) (test_cap K)

/-- The proposed example Y (λ z a. z ⊔ I). -/
noncomputable def loopBody : T K :=
  Context.bracketAbs (.app (.const k) (.app (.app (.const j) .hole) (.const I)))

noncomputable def loop : T K := .app Y (loopBody K)

theorem loop_step (x : K.ExtDomain) :
    K.appE (loopBody K).denote x = K.appE K.combK_E (x ⊔ K.combI_E) := by
  rw [loopBody, Context.eval_bracketAbs]
  simp only [Context.eval, denote_I, show (k : T K).denote = K.combK_E from rfl,
    show (j : T K).denote = K.combJ_E from rfl, K.appE_combJ]

theorem loop_apply (x : K.ExtDomain) :
    K.appE (loop K).denote x = (loop K).denote ⊔ K.combI_E := by
  have he : K.appE (loopBody K).denote (loop K).denote = (loop K).denote := by
    rw [loop, denote_app, denote_Y, K.appE_combY_fix]
  conv_lhs => rw [← he, loop_step, K.appE_combK]

theorem loop_le_constant : (loop K).denote ≤ K.appE K.combK_E K.joinFixE := by
  rw [loop, denote_app, denote_Y]
  apply K.appE_combY_le
  rw [loop_step]
  apply K.appE_mono le_rfl
  refine sup_le ?_ K.identity_le_joinFixE
  apply K.le_iff_appE.mpr
  intro x
  rw [K.appE_combK, joinFixE, K.appE_joinFix]
  exact le_sup_left

theorem loop_witness :
    let x := ofTerm (loop K)
    x ≤ appO (appO x ⊥) ⊥ ∧ x ≠ ⊥ ∧ ¬ ofTerm cap ≤ x := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [← ofTerm_bot, appO_ofTerm, appO_ofTerm]
    apply ofTerm_le.mpr
    apply transfer
    rw [denote_app, denote_app, denote_bot, loop_apply, K.appE_sup, loop_apply,
      K.appE_combI, sup_bot_eq]
    exact le_sup_left
  · intro h
    have he := loop_apply K ⊥
    rw [(ofTerm_eq_bot _).mp h, K.appE_bot, bot_sup_eq] at he
    exact I_ne_bot K he.symm
  · intro h
    apply cap_not_constant K
    apply h.trans
    apply ofTerm_le.mpr
    apply transfer
    rw [denote_app, denote_cap]
    exact loop_le_constant K

theorem completion_dichotomy_fails :
    ∃ x : ObsCompletion (model K), x ≤ appC (appC x ⊥) ⊥ ∧ x ≠ ⊥ ∧ x ≠ TOP := by
  obtain ⟨ha, hb, ht⟩ := loop_witness K
  refine ⟨interpret (loop K), ?_, ?_, ?_⟩
  · rw [interpret, ← embed_bot, appC_embed, appC_embed]
    exact embed_le_iff.mpr ha
  · exact fun h => hb (embedding.injective (h.trans embed_bot.symm))
  · exact fun h => ht ((embed_top_iff _).mp h _)

def seedTerm : Context (model K) :=
  .app (.const (read K)) (.app .hole (.const (.app (read K) (greatest K))))

noncomputable def alternate : T K :=
  Context.bracketAbs (.app (.const Y)
    (.app (.app (.const j) .hole) (.app (.const k) (seedTerm K))))

theorem seed_eval (f : K.ExtDomain) :
    (seedTerm K).eval f = K.appE (test K) (K.appE f (point K)) := by
  simp only [seedTerm, Context.eval, denote_app, denote_read, denote_greatest, test_top]

theorem seed_le (f : K.ExtDomain) :
    (seedTerm K).eval f ≤ K.appE f ((seedTerm K).eval f) := by
  rw [seed_eval, test_apply]
  split
  · rename_i h
    exact (K.app_mono_right K.extRetract (Set.singleton_subset_iff.mpr h)).trans_eq
      (K.appE f (point K)).property
  · exact bot_le

theorem alternate_step (f : K.ExtDomain) :
    K.appE f (K.appE (alternate K).denote f) ⊔ (seedTerm K).eval f =
      K.appE (alternate K).denote f := by
  rw [alternate, Context.eval_bracketAbs]
  simp only [Context.eval, denote_Y, show (k : T K).denote = K.combK_E from rfl,
    show (j : T K).denote = K.combJ_E from rfl, K.appE_combJ]
  have h := K.appE_combY_fix (f ⊔ K.appE K.combK_E ((seedTerm K).eval f))
  rw [K.appE_sup, K.appE_combK] at h
  exact h

theorem alternate_fixed :
    ofTerm (alternate K) = appO (appO (ofTerm s) (ofTerm I)) (ofTerm (alternate K)) := by
  rw [appO_ofTerm, appO_ofTerm]
  apply sound
  apply K.extE
  intro f
  rw [denote_app, denote_app, denote_I]
  change _ = K.appE (K.subsE K.combI_E (alternate K).denote) f
  rw [K.appE_combS, K.appE_combI]
  have h := (seed_le K f).trans (K.appE_mono le_rfl (le_sup_right.trans (alternate_step K f).le))
  exact (alternate_step K f).symm.trans (sup_eq_left.mpr h)

theorem alternate_ne_Y : ofTerm (alternate K) ≠ ofTerm Y := by
  intro h
  have he : ofTerm (.app (alternate K) I) = ⊥ := by
    rw [← appO_ofTerm, h, appO_ofTerm]
    exact ofTerm_bot
  have hb := (ofTerm_eq_bot _).mp he
  rw [denote_app, denote_I] at hb
  have hi := alternate_step K K.combI_E
  have hm : atom K ∈ (point K).val := K.le_app_extRetract _ (Set.mem_singleton _)
  rw [hb, K.appE_combI, bot_sup_eq, seed_eval, K.appE_combI, test_apply, ite_eq_left hm] at hi
  exact point_ne_bot K hi

theorem completion_nonunique :
    ∃ y : ObsCompletion (model K),
      y = appC (appC (interpret s) (interpret I)) y ∧ y ≠ interpret Y := by
  refine ⟨interpret (alternate K), ?_, ?_⟩
  · simp only [interpret, appC_embed]
    exact congrArg embed (alternate_fixed K)
  · exact fun h => alternate_ne_Y K (embedding.injective h)

end Hstar.KappaDomain.KappaCard.Probe
