module

public import Hstar.KappaDomain.ObsQuot

/-! # Order reflection when the greatest graph is representable -/

@[expose] public section

namespace Hstar.KappaDomain.KappaCard.ObsQuot

open SkjlTerm

universe u

variable {K : KappaCard.{u}} {M : K.Assignment}

local notation "TOP" => Top.top

theorem appO_I (x : ObsQuot M) : appO (ofTerm I) x = x := by
  obtain ⟨t, rfl⟩ := ofTerm_surjective x
  rw [appO_ofTerm]
  exact sound (by rw [denote_app, denote_I, K.appE_combI])

theorem appO_B (f g x : ObsQuot M) :
    appO (appO (appO (ofTerm B) f) g) x = appO f (appO g x) := by
  obtain ⟨a, rfl⟩ := ofTerm_surjective f
  obtain ⟨b, rfl⟩ := ofTerm_surjective g
  obtain ⟨c, rfl⟩ := ofTerm_surjective x
  simp only [appO_ofTerm]
  apply sound
  simp only [denote_app, denote_B]
  exact K.appE_combB _ _ _

theorem appO_C (f g x : ObsQuot M) :
    appO (appO (appO (ofTerm C) f) g) x = appO (appO f x) g := by
  obtain ⟨a, rfl⟩ := ofTerm_surjective f
  obtain ⟨b, rfl⟩ := ofTerm_surjective g
  obtain ⟨c, rfl⟩ := ofTerm_surjective x
  simp only [appO_ofTerm]
  apply sound
  simp only [denote_app, denote_C]
  exact K.appE_combC _ _ _

theorem appO_W (f x : ObsQuot M) :
    appO (appO (ofTerm W) f) x = appO (appO f x) x := by
  obtain ⟨a, rfl⟩ := ofTerm_surjective f
  obtain ⟨b, rfl⟩ := ofTerm_surjective x
  simp only [appO_ofTerm]
  apply sound
  simp only [denote_app, denote_W]
  exact K.appE_combW _ _

theorem joinO_isLUB (x y : ObsQuot M) : IsLUB {x, y} (joinO x y) := by
  have aux (a b : SkjlTerm M) : ofTerm a ≤ joinO (ofTerm a) (ofTerm b) ∧
      ofTerm b ≤ joinO (ofTerm a) (ofTerm b) := by
    rw [joinO, appO_ofTerm, appO_ofTerm]
    constructor
    · exact ofTerm_le.mpr (transfer (le_sup_left.trans_eq (K.appE_combJ a.denote b.denote).symm))
    · exact ofTerm_le.mpr (transfer (le_sup_right.trans_eq (K.appE_combJ a.denote b.denote).symm))
  constructor
  · obtain ⟨a, rfl⟩ := ofTerm_surjective x
    obtain ⟨b, rfl⟩ := ofTerm_surjective y
    rintro _ (rfl | h)
    · exact (aux a b).1
    · rw [Set.mem_singleton_iff.mp h]
      exact (aux a b).2
  · intro z hz
    have hx := hz (Set.mem_insert x {y})
    have hy := hz (Set.mem_insert_of_mem x (Set.mem_singleton y))
    have he : joinO z z = z := by
      obtain ⟨a, rfl⟩ := ofTerm_surjective z
      rw [joinO, appO_ofTerm, appO_ofTerm]
      exact sound ((K.appE_combJ a.denote a.denote).trans (sup_idem _))
    exact (appO_mono (appO_mono le_rfl hx) hy).trans_eq he

variable {t : SkjlTerm M} (ht : t.denote = TOP) {f g : ObsQuot M}

include ht

theorem le_top_term (x : ObsQuot M) : x ≤ ofTerm t := by
  obtain ⟨a, rfl⟩ := ofTerm_surjective x
  exact ofTerm_le.mpr (transfer (ht.ge.trans' le_top))

theorem appO_top_term (x : ObsQuot M) : appO (ofTerm t) x = ofTerm t := by
  obtain ⟨a, rfl⟩ := ofTerm_surjective x
  rw [appO_ofTerm]
  exact sound (by rw [denote_app, ht, K.appE_top])

theorem reflect_top (h : ofTerm t ≤ appO f ⊥) : ofTerm t ≤ f := by
  have he : ofTerm t = appO (ofTerm k) (ofTerm t) := by
    rw [appO_ofTerm]
    apply sound
    apply K.extE
    intro a
    change K.appE t.denote a = K.appE (K.appE K.combK_E t.denote) a
    rw [K.appE_combK, ht, K.appE_top]
  refine he.le.trans ((appO_mono le_rfl h).trans ?_)
  obtain ⟨a, rfl⟩ := ofTerm_surjective f
  rw [← ofTerm_bot, appO_ofTerm, appO_ofTerm]
  apply ofTerm_le.mpr
  apply transfer
  apply K.le_iff_appE.mpr
  intro x
  change K.appE (K.appE K.combK_E (K.appE a.denote (bot : SkjlTerm M).denote)) x ≤ _
  rw [K.appE_combK, denote_bot]
  exact K.appE_mono le_rfl bot_le

theorem reflect_bot (h : appO f (ofTerm t) ≤ ⊥) : f ≤ ⊥ := by
  obtain ⟨a, rfl⟩ := ofTerm_surjective f
  rw [appO_ofTerm, le_bot_iff, ofTerm_eq_bot, denote_app, ht] at h
  exact ((ofTerm_eq_bot _).mpr (le_bot_iff.mp (KappaCard.reflect_bot h.le))).le

theorem compose_reflect_top (h : ofTerm t ≤ appO (appO (ofTerm B) f) g) (hg : appO g ⊥ ≤ ⊥) :
    ofTerm t ≤ f := by
  have hx := appO_mono h (le_refl ⊥)
  rw [appO_top_term ht, appO_B, le_bot_iff.mp hg] at hx
  exact reflect_top ht hx

theorem subs_reflect_top (h : ofTerm t ≤ appO (appO (ofTerm s) f) g) (hg : appO g ⊥ ≤ ⊥) :
    ofTerm t ≤ f := by
  have hx := appO_mono h (le_refl ⊥)
  rw [appO_top_term ht, appO_S, le_bot_iff.mp hg] at hx
  exact reflect_top ht (reflect_top ht hx)

theorem tran_reflect_top (h : ofTerm t ≤ appO (appO (ofTerm C) f) ⊥) :
    ofTerm t ≤ f := by
  have hx := appO_mono h (le_refl ⊥)
  rw [appO_top_term ht, appO_C] at hx
  exact reflect_top ht (reflect_top ht hx)

theorem w_reflect_top (h : ofTerm t ≤ appO (ofTerm W) f) :
    ofTerm t ≤ f := by
  have hx := appO_mono h (le_refl ⊥)
  rw [appO_top_term ht, appO_W] at hx
  exact reflect_top ht (reflect_top ht hx)

theorem compose_reflect_bot (h : appO (appO (ofTerm B) f) g ≤ ⊥) (hg : ofTerm t ≤ appO g (ofTerm t)) :
    f ≤ ⊥ := by
  have hx := appO_mono h (le_refl (ofTerm t))
  have he := le_antisymm (le_top_term ht _) hg
  rw [appO_bot, appO_B, he] at hx
  exact reflect_bot ht hx

theorem subs_reflect_bot (h : appO (appO (ofTerm s) f) g ≤ ⊥) (hg : ofTerm t ≤ appO g (ofTerm t)) :
    f ≤ ⊥ := by
  have hx := appO_mono h (le_refl (ofTerm t))
  have he := le_antisymm (le_top_term ht _) hg
  rw [appO_bot, appO_S, he] at hx
  exact reflect_bot ht (reflect_bot ht hx)

theorem tran_reflect_bot (h : appO (appO (ofTerm C) f) (ofTerm t) ≤ ⊥) :
    f ≤ ⊥ := by
  have hx := appO_mono h (le_refl (ofTerm t))
  rw [appO_bot, appO_C] at hx
  exact reflect_bot ht (reflect_bot ht hx)

end Hstar.KappaDomain.KappaCard.ObsQuot
