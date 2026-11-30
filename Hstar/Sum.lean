module

public import Hstar.TypeIntersection
public import Hstar.ConstructorMerging
public import Hstar.AlgebraicTypes
import Hstar.Polynomial.Data

/-! # Disambiguated tagged sums -/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Term

def sumLeftHandler : Term := Expr.closeFin
  ((.app (.app (.var 1) (.app (.app (.const .mergePayload) (.const .inl)) (.var 0)))
    (.const .top) : Expr (Fin 2)).bindFin.bindFin)

def sumRightHandler : Term := Expr.closeFin
  ((.app (.app (.var 1) (.const .top))
    (.app (.app (.const .mergePayload) (.const .inr)) (.var 0)) : Expr (Fin 2)).bindFin.bindFin)

def sumDisambiguator : Term := Expr.closeFin
  ((.app (.app (.var 0) (.app (.const .sumLeftHandler) (.var 0)))
    (.app (.const .sumRightHandler) (.var 0)) : Expr (Fin 1)).bindFin)

def sumCast : Term := .app (.app .intersection .rawSuum) .sumDisambiguator

end Hstar.Term

namespace Hstar.Observation.Behavior

def sumLeftHandler (p : Behavior) : Behavior := app (Algebra.denote .sumLeftHandler) p

def sumRightHandler (p : Behavior) : Behavior := app (Algebra.denote .sumRightHandler) p

def sumDisambiguator : Behavior := Algebra.denote .sumDisambiguator

def sumCast : Behavior := Algebra.denote .sumCast

theorem sumLeftHandler_apply (p a : Behavior) :
    app (sumLeftHandler p) a = app (app p (mergePayload (Algebra.denote .inl) a)) ⊤ := by
  simp only [sumLeftHandler, Term.sumLeftHandler, Expr.denote_closeFin,
    Expr.eval_bindFin_apply, Algebra.eval, Fin.cases_zero, denote_top]
  rfl

theorem sumRightHandler_apply (p a : Behavior) :
    app (sumRightHandler p) a = app (app p ⊤) (mergePayload (Algebra.denote .inr) a) := by
  simp only [sumRightHandler, Term.sumRightHandler, Expr.denote_closeFin,
    Expr.eval_bindFin_apply, Algebra.eval, Fin.cases_zero, denote_top]
  rfl

theorem sumDisambiguator_apply (p : Behavior) :
    app sumDisambiguator p = app (app p (sumLeftHandler p)) (sumRightHandler p) := by
  simp only [sumDisambiguator, Term.sumDisambiguator, Expr.denote_closeFin,
    Expr.eval_bindFin_apply, Algebra.eval, Fin.cases_zero]
  rfl

theorem sumCast_eq_intersection : sumCast = intersection rawSuum sumDisambiguator :=
  intersection_apply _ _

theorem sumDisambiguator_bot : app sumDisambiguator ⊥ = ⊥ := by
  rw [sumDisambiguator_apply, bot_apply, bot_apply]

theorem sumDisambiguator_inl (a : Behavior) : app sumDisambiguator (inl a) = inl a := by
  rw [sumDisambiguator_apply, inl_apply, sumLeftHandler_apply, inl_apply, mergePayload_apply, sup_idem]
  rfl

theorem sumDisambiguator_inr (a : Behavior) : app sumDisambiguator (inr a) = inr a := by
  rw [sumDisambiguator_apply, inr_apply, sumRightHandler_apply, inr_apply, mergePayload_apply, sup_idem]
  rfl

theorem sumCast_bot : app sumCast ⊥ = ⊥ := by
  rw [sumCast_eq_intersection, intersection_fixed_iff]
  exact ⟨SuumNatural.bot.fixed.le, sumDisambiguator_bot.le⟩

theorem sumCast_inl (a : Behavior) : app sumCast (inl a) = inl a := by
  rw [sumCast_eq_intersection, intersection_fixed_iff]
  exact ⟨(SuumNatural.inl a).fixed.le, (sumDisambiguator_inl a).le⟩

theorem sumCast_inr (a : Behavior) : app sumCast (inr a) = inr a := by
  rw [sumCast_eq_intersection, intersection_fixed_iff]
  exact ⟨(SuumNatural.inr a).fixed.le, (sumDisambiguator_inr a).le⟩

theorem sumCast_extensive (p : Behavior) : p ≤ app sumCast p := by
  rw [sumCast_eq_intersection]
  exact intersection_extensive _ _ _

theorem sumCast_idempotent (p : Behavior) : app sumCast (app sumCast p) = app sumCast p := by
  rw [sumCast_eq_intersection]
  exact intersection_idempotent _ _ _

theorem sumCast_top : app sumCast ⊤ = ⊤ :=
  _root_.le_top.antisymm (sumCast_extensive ⊤)

theorem sum_merge_left_lower {p a b : Behavior} (hd : app sumDisambiguator p ≤ p)
    (ha : inl a ≤ p) (hb : inl b ≤ p) : inl (a ⊔ b) ≤ p := by
  have houter := app_mono (app_mono ha (le_refl (sumLeftHandler p))) (le_refl (sumRightHandler p))
  rw [inl_apply, sumLeftHandler_apply, ← sumDisambiguator_apply] at houter
  have hinner := app_mono (app_mono hb (le_refl (mergePayload (Algebra.denote .inl) a)))
    (le_refl (⊤ : Behavior))
  rw [inl_apply, mergePayload_apply] at hinner
  exact hinner.trans (houter.trans hd)

theorem sum_merge_right_lower {p a b : Behavior} (hd : app sumDisambiguator p ≤ p)
    (ha : inr a ≤ p) (hb : inr b ≤ p) : inr (a ⊔ b) ≤ p := by
  have houter := app_mono (app_mono ha (le_refl (sumLeftHandler p))) (le_refl (sumRightHandler p))
  rw [inr_apply, sumRightHandler_apply, ← sumDisambiguator_apply] at houter
  have hinner := app_mono (app_mono hb (le_refl (⊤ : Behavior)))
    (le_refl (mergePayload (Algebra.denote .inr) a))
  rw [inr_apply, mergePayload_apply] at hinner
  exact hinner.trans (houter.trans hd)

theorem sum_mixed_top {p : Behavior} (hd : app sumDisambiguator p ≤ p)
    (hl : inl ⊥ ≤ p) (hr : inr ⊥ ≤ p) : p = ⊤ := by
  have houter := app_mono (app_mono hl (le_refl (sumLeftHandler p))) (le_refl (sumRightHandler p))
  rw [inl_apply, sumLeftHandler_apply, ← sumDisambiguator_apply] at houter
  have hinner := app_mono (app_mono hr (le_refl (mergePayload (Algebra.denote .inl) ⊥)))
    (le_refl (⊤ : Behavior))
  rw [inr_apply, top_apply] at hinner
  exact _root_.le_top.antisymm (hinner.trans (houter.trans hd))

theorem sumCast_inl_join (a b : Behavior) : app sumCast (inl a ⊔ inl b) = inl (a ⊔ b) := by
  apply le_antisymm
  · exact (app_mono le_rfl (sup_le (app_mono le_rfl le_sup_left)
      (app_mono le_rfl le_sup_right))).trans_eq (sumCast_inl _)
  · have hd := intersection_right rawSuum sumDisambiguator (inl a ⊔ inl b)
    rw [← sumCast_eq_intersection] at hd
    exact sum_merge_left_lower hd (le_sup_left.trans (sumCast_extensive _))
      (le_sup_right.trans (sumCast_extensive _))

theorem sumCast_inr_join (a b : Behavior) : app sumCast (inr a ⊔ inr b) = inr (a ⊔ b) := by
  apply le_antisymm
  · exact (app_mono le_rfl (sup_le (app_mono le_rfl le_sup_left)
      (app_mono le_rfl le_sup_right))).trans_eq (sumCast_inr _)
  · have hd := intersection_right rawSuum sumDisambiguator (inr a ⊔ inr b)
    rw [← sumCast_eq_intersection] at hd
    exact sum_merge_right_lower hd (le_sup_left.trans (sumCast_extensive _))
      (le_sup_right.trans (sumCast_extensive _))

theorem sumCast_mixed : app sumCast (inl ⊥ ⊔ inr ⊥) = ⊤ := by
  have hd := intersection_right rawSuum sumDisambiguator (inl ⊥ ⊔ inr ⊥)
  rw [← sumCast_eq_intersection] at hd
  exact sum_mixed_top hd (le_sup_left.trans (sumCast_extensive _))
    (le_sup_right.trans (sumCast_extensive _))

theorem suum_constructor_cases {v : Behavior} (i : Fin 2) (xs : List Behavior)
    (hlen : xs.length = suumArity i)
    (heval : ∀ env : Fin 2 → Behavior,
      applyList v (List.ofFn env).reverse = applyList (env i) xs) :
    (∃ a, v = inl a) ∨ ∃ a, v = inr a := by
  have hn : xs.length = 1 := hlen
  cases xs with
  | nil => simp at hn
  | cons a xs =>
    have hz : xs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hn; omega)
    subst xs
    rcases i with ⟨i, hi⟩
    have hs : i = 0 ∨ i = 1 := by omega
    rcases hs with rfl | rfl
    · refine Or.inr ⟨a, ?_⟩
      apply ext
      intro x
      apply ext
      intro y
      have he := heval (Fin.cases y (Fin.cases x Fin.elim0))
      change app (app v x) y = app y a at he
      rw [inr_apply]
      exact he
    · refine Or.inl ⟨a, ?_⟩
      apply ext
      intro x
      apply ext
      intro y
      have he := heval (Fin.cases y (Fin.cases x Fin.elim0))
      change app (app v x) y = app x a at he
      rw [inl_apply]
      exact he

theorem suum_constructor_join_le {v p z : Behavior}
    (hv : Polynomial.ConstructorJoin suumArity v) (hp : v ≤ p)
    (hl : ∀ a, inl a ≤ p → inl a ≤ z) (hr : ∀ a, inr a ≤ p → inr a ≤ z) : v ≤ z := by
  induction hv with
  | bot => exact _root_.bot_le
  | head i xs hlen heval =>
    rcases suum_constructor_cases i xs hlen heval with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact hl a hp
    · exact hr a hp
  | sup hv hw ihv ihw =>
    exact sup_le (ihv (le_sup_left.trans hp)) (ihw (le_sup_right.trans hp))

theorem suum_join_left_payload_le {v p : Behavior}
    (hv : Polynomial.ConstructorJoin suumArity v) (hp : v ≤ p)
    (hd : app sumDisambiguator p ≤ p) (hl : inl ⊥ ≤ p) (hr : ¬ inr ⊥ ≤ p) :
    inl (app (app v (Algebra.denote .identity)) ⊤) ≤ p := by
  induction hv with
  | bot => simpa only [bot_apply] using hl
  | head i xs hlen heval =>
    rcases suum_constructor_cases i xs hlen heval with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · simpa only [inl_apply, identity_apply] using hp
    · exact False.elim (hr ((app_mono le_rfl _root_.bot_le).trans hp))
  | sup hv hw ihv ihw =>
    rw [sup_app, sup_app]
    exact sum_merge_left_lower hd (ihv (le_sup_left.trans hp)) (ihw (le_sup_right.trans hp))

theorem suum_join_right_payload_le {v p : Behavior}
    (hv : Polynomial.ConstructorJoin suumArity v) (hp : v ≤ p)
    (hd : app sumDisambiguator p ≤ p) (hl : ¬ inl ⊥ ≤ p) (hr : inr ⊥ ≤ p) :
    inr (app (app v ⊤) (Algebra.denote .identity)) ≤ p := by
  induction hv with
  | bot => simpa only [bot_apply] using hr
  | head i xs hlen heval =>
    rcases suum_constructor_cases i xs hlen heval with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact False.elim (hl ((app_mono le_rfl _root_.bot_le).trans hp))
    · simpa only [inr_apply, identity_apply] using hp
  | sup hv hw ihv ihw =>
    rw [sup_app, sup_app]
    exact sum_merge_right_lower hd (ihv (le_sup_left.trans hp)) (ihw (le_sup_right.trans hp))

theorem suum_fixed_le_of_constructor_bounds {p z : Behavior} (hp : p ≤ suumEnvelope)
    (hraw : app rawSuum p = p)
    (hl : ∀ a, inl a ≤ p → inl a ≤ z) (hr : ∀ a, inr a ≤ p → inr a ≤ z) : p ≤ z := by
  have h := Polynomial.Cast.le_of_constructor_joins suumCast
    ((suum_valid_iff p).mpr ((suumErase_le_identity_iff p).mpr hp))
    (fun v hv hvp => suum_constructor_join_le hv (hvp.trans_eq hraw) hl hr)
  change app rawSuum p ≤ z at h
  rwa [hraw] at h

theorem suum_left_reconstruct {p : Behavior} (hp : p ≤ suumEnvelope)
    (hraw : app rawSuum p = p) (hd : app sumDisambiguator p ≤ p)
    (hl : inl ⊥ ≤ p) (hr : ¬ inr ⊥ ≤ p) : p = inl (app (app p (Algebra.denote .identity)) ⊤) := by
  apply le_antisymm
  · apply suum_fixed_le_of_constructor_bounds hp hraw
    · intro a ha
      apply app_mono le_rfl
      have he := app_mono (app_mono ha (le_refl (Algebra.denote .identity : Behavior)))
        (le_refl (⊤ : Behavior))
      rwa [inl_apply, identity_apply] at he
    · intro a ha
      exact False.elim (hr ((app_mono le_rfl _root_.bot_le).trans ha))
  · let c : Observation.Context := .appRight (.ofTerm .inl) (.appLeft (.appLeft .hole (.ofTerm .identity)) .top)
    have hc (v : Behavior) : c.act v = inl (app (app v (Algebra.denote .identity)) ⊤) := by
      change app (ofCode (.ofTerm .inl)) (app (app v (ofCode (.ofTerm .identity))) ⊤) = _
      rw [← denote_eq, ← denote_eq]
      rfl
    have h := Polynomial.context_le_of_constructor_joins suumCast (suum_traceCover p)
      ((suum_valid_iff p).mpr ((suumErase_le_identity_iff p).mpr hp)) c
      (z := p) (fun v hv hvp => by
        rw [hc]
        exact suum_join_left_payload_le hv (hvp.trans_eq hraw) hd hl hr)
    rw [hc] at h
    change inl (app (app (app rawSuum p) (Algebra.denote .identity)) ⊤) ≤ p at h
    rwa [hraw] at h

theorem suum_right_reconstruct {p : Behavior} (hp : p ≤ suumEnvelope)
    (hraw : app rawSuum p = p) (hd : app sumDisambiguator p ≤ p)
    (hl : ¬ inl ⊥ ≤ p) (hr : inr ⊥ ≤ p) : p = inr (app (app p ⊤) (Algebra.denote .identity)) := by
  apply le_antisymm
  · apply suum_fixed_le_of_constructor_bounds hp hraw
    · intro a ha
      exact False.elim (hl ((app_mono le_rfl _root_.bot_le).trans ha))
    · intro a ha
      apply app_mono le_rfl
      have he := app_mono (app_mono ha (le_refl (⊤ : Behavior)))
        (le_refl (Algebra.denote .identity : Behavior))
      rwa [inr_apply, identity_apply] at he
  · let c : Observation.Context := .appRight (.ofTerm .inr) (.appLeft (.appLeft .hole .top) (.ofTerm .identity))
    have hc (v : Behavior) : c.act v = inr (app (app v ⊤) (Algebra.denote .identity)) := by
      change app (ofCode (.ofTerm .inr)) (app (app v ⊤) (ofCode (.ofTerm .identity))) = _
      rw [← denote_eq, ← denote_eq]
      rfl
    have h := Polynomial.context_le_of_constructor_joins suumCast (suum_traceCover p)
      ((suum_valid_iff p).mpr ((suumErase_le_identity_iff p).mpr hp)) c
      (z := p) (fun v hv hvp => by
        rw [hc]
        exact suum_join_right_payload_le hv (hvp.trans_eq hraw) hd hl hr)
    rw [hc] at h
    change inr (app (app (app rawSuum p) ⊤) (Algebra.denote .identity)) ≤ p at h
    rwa [hraw] at h

theorem sumCast_fixed_iff (p : Behavior) :
    app sumCast p = p ↔ p = ⊤ ∨ (∃ a, p = inl a) ∨ (∃ a, p = inr a) ∨ p = ⊥ := by
  constructor
  · intro h
    have hd := (intersection_fixed_iff rawSuum sumDisambiguator p).mp (sumCast_eq_intersection ▸ h)
    have hraw : app rawSuum p = p := hd.1.antisymm (rawSuum_extensive p)
    by_cases hp : p ≤ suumEnvelope
    · by_cases hl : inl ⊥ ≤ p
      · by_cases hr : inr ⊥ ≤ p
        · exact Or.inl (sum_mixed_top hd.2 hl hr)
        · exact Or.inr (Or.inl ⟨_, suum_left_reconstruct hp hraw hd.2 hl hr⟩)
      · by_cases hr : inr ⊥ ≤ p
        · exact Or.inr (Or.inr (Or.inl ⟨_, suum_right_reconstruct hp hraw hd.2 hl hr⟩))
        · apply Or.inr ∘ Or.inr ∘ Or.inr
          apply le_antisymm ?_ _root_.bot_le
          apply suum_fixed_le_of_constructor_bounds hp hraw
          · intro a ha
            exact False.elim (hl ((app_mono le_rfl _root_.bot_le).trans ha))
          · intro a ha
            exact False.elim (hr ((app_mono le_rfl _root_.bot_le).trans ha))
    · exact Or.inl (hraw.symm.trans (rawSuum_raise_of_not_le_envelope hp))
  · rintro (rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl)
    · exact sumCast_top
    · exact sumCast_inl a
    · exact sumCast_inr a
    · exact sumCast_bot

theorem sumCast_range (x : Behavior) :
    app sumCast x = ⊤ ∨
      app sumCast x = inl (app (app (app sumCast x) (Algebra.denote .identity)) ⊤) ∨
      app sumCast x = inr (app (app (app sumCast x) ⊤) (Algebra.denote .identity)) ∨ x = ⊥ := by
  rcases (sumCast_fixed_iff _).mp (sumCast_idempotent x) with h | ⟨a, h⟩ | ⟨a, h⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by rw [h, inl_apply, identity_apply]))
  · exact Or.inr (Or.inr (Or.inl (by rw [h, inr_apply, identity_apply])))
  · exact Or.inr (Or.inr (Or.inr (_root_.bot_le.antisymm' (h ▸ sumCast_extensive x))))

theorem closure_sumCast : closure sumCast = sumCast := by
  rw [sumCast_eq_intersection]
  exact closure_intersection _ _

theorem sumCast_comp_le_iff (f g : Behavior) :
    Algebra.comp f sumCast ≤ Algebra.comp g sumCast ↔
      app f ⊤ ≤ app g ⊤ ∧
      Algebra.comp f (Algebra.denote .inl) ≤ Algebra.comp g (Algebra.denote .inl) ∧
      Algebra.comp f (Algebra.denote .inr) ≤ Algebra.comp g (Algebra.denote .inr) ∧
      app f ⊥ ≤ app g ⊥ := by
  rw [comp_le_iff_of_idempotent sumCast f g sumCast_idempotent]
  constructor
  · intro h
    refine ⟨h ⊤ sumCast_top, ?_, ?_, h ⊥ sumCast_bot⟩
    · apply Algebra.le_of_app_le
      intro a
      change app (Algebra.comp f (Algebra.denote .inl)) a ≤ app (Algebra.comp g (Algebra.denote .inl)) a
      simpa only [comp_apply, inl] using h _ (sumCast_inl a)
    · apply Algebra.le_of_app_le
      intro a
      change app (Algebra.comp f (Algebra.denote .inr)) a ≤ app (Algebra.comp g (Algebra.denote .inr)) a
      simpa only [comp_apply, inr] using h _ (sumCast_inr a)
  · rintro ⟨ht, hl, hr, hb⟩ p hp
    rcases (sumCast_fixed_iff p).mp hp with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
    · exact ht
    · have he := app_mono hl (le_refl a)
      simpa only [comp_apply, inl] using he
    · have he := app_mono hr (le_refl a)
      simpa only [comp_apply, inr] using he
    · exact hb

end Hstar.Observation.Behavior
