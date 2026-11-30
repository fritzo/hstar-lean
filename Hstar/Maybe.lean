module

public import Hstar.TypeIntersection
public import Hstar.ConstructorMerging
public import Hstar.AlgebraicTypes
import Hstar.Polynomial.Data

/-! # Disambiguated optional values -/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Term

/-- λy z. INR (y ⊔ z). -/
def someMerge : Term := .app .mergePayload .inr

/-- λx y. x TOP (someMerge y). -/
def maybeHandler : Term := Expr.closeFin
  ((.app (.app (.var 1) (.const .top)) (.app (.const .someMerge) (.var 0)) :
    Expr (Fin 2)).bindFin.bindFin)

def maybeDisambiguator : Term := Expr.closeFin
  ((.app (.app (.var 0) (.app (.app (.var 0) (.const .k)) (.const .top)))
    (.app (.const .maybeHandler) (.var 0)) : Expr (Fin 1)).bindFin)

def maybeCast : Term := .app (.app .intersection .rawMaaybe) .maybeDisambiguator

end Hstar.Term

namespace Hstar.Observation.Behavior

def someMerge (a : Behavior) : Behavior := app (Algebra.denote .someMerge) a

def maybeHandler (p : Behavior) : Behavior := app (Algebra.denote .maybeHandler) p

def maybeDisambiguator : Behavior := Algebra.denote .maybeDisambiguator

def maybeCast : Behavior := Algebra.denote .maybeCast

theorem someMerge_apply (a b : Behavior) : app (someMerge a) b = inr (a ⊔ b) :=
  mergePayload_apply (Algebra.denote .inr) a b

theorem maybeHandler_apply (p a : Behavior) :
    app (maybeHandler p) a = app (app p ⊤) (someMerge a) := by
  simp only [maybeHandler, Term.maybeHandler, Expr.denote_closeFin,
    Expr.eval_bindFin_apply, Algebra.eval, Fin.cases_zero, denote_top]
  rfl

theorem maybeDisambiguator_apply (p : Behavior) :
    app maybeDisambiguator p = app (app p (app (app p (Algebra.denote .k)) ⊤)) (maybeHandler p) := by
  simp only [maybeDisambiguator, Term.maybeDisambiguator, Expr.denote_closeFin,
    Expr.eval_bindFin_apply, Algebra.eval, Fin.cases_zero, denote_top]
  rfl

theorem maybeCast_eq_intersection : maybeCast = intersection rawMaaybe maybeDisambiguator :=
  intersection_apply _ _

theorem maybeDisambiguator_bot : app maybeDisambiguator ⊥ = ⊥ := by
  rw [maybeDisambiguator_apply, bot_apply, bot_apply]

theorem maybeDisambiguator_k : app maybeDisambiguator (Algebra.denote .k) = Algebra.denote .k := by
  rw [maybeDisambiguator_apply, k_apply, k_apply]

theorem maybeDisambiguator_inr (a : Behavior) : app maybeDisambiguator (inr a) = inr a := by
  rw [maybeDisambiguator_apply, inr_apply, maybeHandler_apply, inr_apply, someMerge_apply, sup_idem]

theorem maybeCast_bot : app maybeCast ⊥ = ⊥ := by
  rw [maybeCast_eq_intersection, intersection_fixed_iff]
  exact ⟨MaaybeNatural.bot.fixed.le, maybeDisambiguator_bot.le⟩

theorem maybeCast_k : app maybeCast (Algebra.denote .k) = Algebra.denote .k := by
  rw [maybeCast_eq_intersection, intersection_fixed_iff]
  exact ⟨MaaybeNatural.none.fixed.le, maybeDisambiguator_k.le⟩

theorem maybeCast_inr (a : Behavior) : app maybeCast (inr a) = inr a := by
  rw [maybeCast_eq_intersection, intersection_fixed_iff]
  exact ⟨(MaaybeNatural.some a).fixed.le, (maybeDisambiguator_inr a).le⟩

theorem maybeCast_extensive (p : Behavior) : p ≤ app maybeCast p := by
  rw [maybeCast_eq_intersection]
  exact intersection_extensive _ _ _

theorem maybeCast_idempotent (p : Behavior) : app maybeCast (app maybeCast p) = app maybeCast p := by
  rw [maybeCast_eq_intersection]
  exact intersection_idempotent _ _ _

theorem maybeCast_top : app maybeCast ⊤ = ⊤ :=
  _root_.le_top.antisymm (maybeCast_extensive ⊤)

/-- The disambiguator merges any two payloads already admitted by p. -/
theorem maybe_merge_lower {p a b : Behavior} (hd : app maybeDisambiguator p ≤ p)
    (ha : inr a ≤ p) (hb : inr b ≤ p) : inr (a ⊔ b) ≤ p := by
  have houter := app_mono (app_mono ha (le_refl (app (app p (Algebra.denote .k)) ⊤)))
    (le_refl (maybeHandler p))
  rw [inr_apply, maybeHandler_apply, ← maybeDisambiguator_apply] at houter
  have hinner := app_mono (app_mono hb (le_refl (⊤ : Behavior))) (le_refl (someMerge a))
  rw [inr_apply, someMerge_apply] at hinner
  exact hinner.trans (houter.trans hd)

/-- NONE and SOME cannot coexist in a proper disambiguated value. -/
theorem maybe_mixed_top {p : Behavior} (hd : app maybeDisambiguator p ≤ p)
    (hk : (Algebra.denote .k : Behavior) ≤ p) (hr : inr ⊥ ≤ p) : p = ⊤ := by
  have houter := app_mono (app_mono hr (le_refl (app (app p (Algebra.denote .k)) ⊤)))
    (le_refl (maybeHandler p))
  rw [inr_apply, maybeHandler_apply, ← maybeDisambiguator_apply] at houter
  have hinner := app_mono (app_mono hk (le_refl (⊤ : Behavior))) (le_refl (someMerge ⊥))
  rw [k_apply] at hinner
  exact _root_.le_top.antisymm (hinner.trans (houter.trans hd))

theorem maybeCast_inr_join (a b : Behavior) :
    app maybeCast (inr a ⊔ inr b) = inr (a ⊔ b) := by
  apply le_antisymm
  · exact (app_mono le_rfl (sup_le (app_mono le_rfl le_sup_left)
      (app_mono le_rfl le_sup_right))).trans_eq (maybeCast_inr _)
  · have hd := intersection_right rawMaaybe maybeDisambiguator (inr a ⊔ inr b)
    rw [← maybeCast_eq_intersection] at hd
    exact maybe_merge_lower hd (le_sup_left.trans (maybeCast_extensive _))
      (le_sup_right.trans (maybeCast_extensive _))

theorem maybeCast_mixed : app maybeCast (Algebra.denote .k ⊔ inr ⊥) = ⊤ := by
  have hd := intersection_right rawMaaybe maybeDisambiguator (Algebra.denote .k ⊔ inr ⊥)
  rw [← maybeCast_eq_intersection] at hd
  exact maybe_mixed_top hd (le_sup_left.trans (maybeCast_extensive _))
    (le_sup_right.trans (maybeCast_extensive _))

/-- An actual constructor of the MAAYBE signature has exactly one of its two shapes. -/
theorem maaybe_constructor_cases {v : Behavior} (i : Fin 2) (xs : List Behavior)
    (hlen : xs.length = maaybeArity i)
    (heval : ∀ env : Fin 2 → Behavior,
      applyList v (List.ofFn env).reverse = applyList (env i) xs) :
    v = Algebra.denote .k ∨ ∃ a, v = inr a := by
  rcases i with ⟨i, hi⟩
  have hs : i = 0 ∨ i = 1 := by omega
  rcases hs with rfl | rfl
  · have hn : xs.length = 1 := hlen
    cases xs with
    | nil => simp at hn
    | cons a xs =>
      have hz : xs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hn; omega)
      subst xs
      refine Or.inr ⟨a, ?_⟩
      apply ext
      intro x
      apply ext
      intro y
      have he := heval (Fin.cases y (Fin.cases x Fin.elim0))
      change app (app v x) y = app y a at he
      rw [inr_apply]
      exact he
  · have hn : xs = [] := List.length_eq_zero_iff.mp hlen
    subst xs
    apply Or.inl
    apply ext
    intro x
    apply ext
    intro y
    have he := heval (Fin.cases y (Fin.cases x Fin.elim0))
    change app (app v x) y = x at he
    rw [k_apply]
    exact he

/-- Eliminate finite constructor joins using their actual constructor inhabitants. -/
theorem maaybe_constructor_join_le {v p z : Behavior}
    (hv : Polynomial.ConstructorJoin maaybeArity v) (hp : v ≤ p)
    (hk : (Algebra.denote .k : Behavior) ≤ p → Algebra.denote .k ≤ z)
    (hr : ∀ a, inr a ≤ p → inr a ≤ z) : v ≤ z := by
  induction hv with
  | bot => exact _root_.bot_le
  | head i xs hlen heval =>
    rcases maaybe_constructor_cases i xs hlen heval with rfl | ⟨a, rfl⟩
    · exact hk hp
    · exact hr a hp
  | sup hv hw ihv ihw =>
    exact sup_le (ihv (le_sup_left.trans hp)) (ihw (le_sup_right.trans hp))

/-- Merge a finite right-tag join's entire extracted payload into p.
The baseline SOME BOT handles the empty join. -/
theorem maaybe_join_payload_le {v p : Behavior}
    (hv : Polynomial.ConstructorJoin maaybeArity v) (hp : v ≤ p)
    (hd : app maybeDisambiguator p ≤ p) (hk : ¬ (Algebra.denote .k : Behavior) ≤ p)
    (hr : inr ⊥ ≤ p) : inr (app (app v ⊤) (Algebra.denote .identity)) ≤ p := by
  induction hv with
  | bot => simpa only [bot_apply] using hr
  | head i xs hlen heval =>
    rcases maaybe_constructor_cases i xs hlen heval with rfl | ⟨a, rfl⟩
    · exact False.elim (hk hp)
    · simpa only [inr_apply, identity_apply] using hp
  | sup hv hw ihv ihw =>
    rw [sup_app, sup_app]
    exact maybe_merge_lower hd (ihv (le_sup_left.trans hp)) (ihw (le_sup_right.trans hp))

theorem maaybe_fixed_le_of_constructor_bounds {p z : Behavior} (hp : p ≤ maaybeEnvelope)
    (hraw : app rawMaaybe p = p)
    (hk : (Algebra.denote .k : Behavior) ≤ p → Algebra.denote .k ≤ z)
    (hr : ∀ a, inr a ≤ p → inr a ≤ z) : p ≤ z := by
  have h := Polynomial.Cast.le_of_constructor_joins maaybeCast
    ((maaybe_valid_iff p).mpr ((maaybeErase_le_identity_iff p).mpr hp))
    (fun v hv hl => maaybe_constructor_join_le hv (hl.trans_eq hraw) hk hr)
  change app rawMaaybe p ≤ z at h
  rwa [hraw] at h

theorem maybeCast_fixed_iff (p : Behavior) :
    app maybeCast p = p ↔
      p = ⊤ ∨ p = Algebra.denote .k ∨ (∃ a, p = inr a) ∨ p = ⊥ := by
  constructor
  · intro h
    have hd := (intersection_fixed_iff rawMaaybe maybeDisambiguator p).mp
      (maybeCast_eq_intersection ▸ h)
    have hraw : app rawMaaybe p = p := hd.1.antisymm (rawMaaybe_extensive p)
    by_cases hp : p ≤ maaybeEnvelope
    · by_cases hk : (Algebra.denote .k : Behavior) ≤ p
      · by_cases hr : inr ⊥ ≤ p
        · exact Or.inl (maybe_mixed_top hd.2 hk hr)
        · apply Or.inr ∘ Or.inl
          apply le_antisymm ?_ hk
          apply maaybe_fixed_le_of_constructor_bounds hp hraw (fun _ => le_rfl)
          intro a ha
          exact False.elim (hr ((app_mono le_rfl _root_.bot_le).trans ha))
      · by_cases hr : inr ⊥ ≤ p
        · apply Or.inr ∘ Or.inr ∘ Or.inl
          refine ⟨app (app p ⊤) (Algebra.denote .identity), le_antisymm ?_ ?_⟩
          · apply maaybe_fixed_le_of_constructor_bounds hp hraw (fun hn => False.elim (hk hn))
            intro a ha
            apply app_mono le_rfl
            have he := app_mono (app_mono ha (le_refl (⊤ : Behavior)))
              (le_refl (Algebra.denote .identity : Behavior))
            rwa [inr_apply, identity_apply] at he
          · let c : Observation.Context := .appRight (.ofTerm .inr)
              (.appLeft (.appLeft .hole .top) (.ofTerm .identity))
            have hc (v : Behavior) : c.act v = inr (app (app v ⊤) (Algebra.denote .identity)) := by
              change app (ofCode (.ofTerm .inr)) (app (app v ⊤) (ofCode (.ofTerm .identity))) = _
              rw [← denote_eq, ← denote_eq]
              rfl
            have hl := Polynomial.context_le_of_constructor_joins maaybeCast (maaybe_traceCover p)
              ((maaybe_valid_iff p).mpr ((maaybeErase_le_identity_iff p).mpr hp)) c
              (z := p) (fun v hv hl => by
                rw [hc]
                exact maaybe_join_payload_le hv (hl.trans_eq hraw) hd.2 hk hr)
            rw [hc] at hl
            change inr (app (app (app rawMaaybe p) ⊤) (Algebra.denote .identity)) ≤ p at hl
            rwa [hraw] at hl
        · apply Or.inr ∘ Or.inr ∘ Or.inr
          apply le_antisymm ?_ _root_.bot_le
          apply maaybe_fixed_le_of_constructor_bounds hp hraw (fun hn => False.elim (hk hn))
          intro a ha
          exact False.elim (hr ((app_mono le_rfl _root_.bot_le).trans ha))
    · exact Or.inl (hraw.symm.trans (rawMaaybe_raise_of_not_le_envelope hp))
  · rintro (rfl | rfl | ⟨a, rfl⟩ | rfl)
    · exact maybeCast_top
    · exact maybeCast_k
    · exact maybeCast_inr a
    · exact maybeCast_bot

theorem maybeCast_range (x : Behavior) :
    app maybeCast x = ⊤ ∨ app maybeCast x = Algebra.denote .k ∨
      app maybeCast x = inr (app (app (app maybeCast x) ⊤) (Algebra.denote .identity)) ∨ x = ⊥ := by
  rcases (maybeCast_fixed_iff _).mp (maybeCast_idempotent x) with h | h | ⟨a, h⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (by rw [h, inr_apply, identity_apply])))
  · exact Or.inr (Or.inr (Or.inr (_root_.bot_le.antisymm' (h ▸ maybeCast_extensive x))))

theorem closure_maybeCast : closure maybeCast = maybeCast := by
  rw [maybeCast_eq_intersection]
  exact closure_intersection _ _

theorem maybeCast_comp_le_iff (f g : Behavior) :
    Algebra.comp f maybeCast ≤ Algebra.comp g maybeCast ↔
      app f ⊤ ≤ app g ⊤ ∧ app f (Algebra.denote .k) ≤ app g (Algebra.denote .k) ∧
      Algebra.comp f (Algebra.denote .inr) ≤ Algebra.comp g (Algebra.denote .inr) ∧
      app f ⊥ ≤ app g ⊥ := by
  rw [comp_le_iff_of_idempotent maybeCast f g maybeCast_idempotent]
  constructor
  · intro h
    refine ⟨h ⊤ maybeCast_top, h _ maybeCast_k, ?_, h ⊥ maybeCast_bot⟩
    apply Algebra.le_of_app_le
    intro a
    change app (Algebra.comp f (Algebra.denote .inr)) a ≤ app (Algebra.comp g (Algebra.denote .inr)) a
    simpa only [comp_apply, inr] using h _ (maybeCast_inr a)
  · rintro ⟨ht, hk, hr, hb⟩ p hp
    rcases (maybeCast_fixed_iff p).mp hp with rfl | rfl | ⟨a, rfl⟩ | rfl
    · exact ht
    · exact hk
    · have he := app_mono hr (le_refl a)
      simpa only [comp_apply, inr] using he
    · exact hb

end Hstar.Observation.Behavior
