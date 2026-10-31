module

public import Hstar.AlgebraicTypes
public import Hstar.TypeIntersection

/-! # Disambiguated products and projection reconstruction -/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Term

def prodDisambiguator : Term := Expr.closeFin
  ((.app (.app (.const .pair) (.app (.var 0) (.const .k)))
    (.app (.var 0) (.const (.app .k .identity))) : Expr (Fin 1)).bindFin)

def prodCast : Term := .app (.app .intersection .rawProod) .prodDisambiguator

end Hstar.Term

namespace Hstar.Observation.Behavior

def prodDisambiguator : Behavior := Algebra.denote .prodDisambiguator

def prodCast : Behavior := Algebra.denote .prodCast

theorem prodDisambiguator_apply (p : Behavior) :
    app prodDisambiguator p = Algebra.pair (app p (Algebra.denote .k)) (app p falseSelector) := by
  simp only [prodDisambiguator, Term.prodDisambiguator, Expr.denote_closeFin,
    Expr.eval_bindFin_apply, Algebra.eval, Fin.cases_zero]
  rfl

theorem prodCast_eq_intersection : prodCast = intersection rawProod prodDisambiguator :=
  intersection_apply _ _

theorem pair_false_apply (a b : Behavior) : app (Algebra.pair a b) falseSelector = b := by
  rw [pair_apply, falseSelector_apply]

theorem pair_k_apply (a b : Behavior) : app (Algebra.pair a b) (Algebra.denote .k) = a := by
  rw [pair_apply, k_apply]

theorem prodDisambiguator_pair (a b : Behavior) :
    app prodDisambiguator (Algebra.pair a b) = Algebra.pair a b := by
  rw [prodDisambiguator_apply, pair_k_apply, pair_false_apply]

theorem prodCast_pair (a b : Behavior) : app prodCast (Algebra.pair a b) = Algebra.pair a b := by
  rw [prodCast_eq_intersection, intersection_fixed_iff]
  exact ⟨(ProodNatural.pair a b).fixed.le, (prodDisambiguator_pair a b).le⟩

theorem prodCast_extensive (x : Behavior) : x ≤ app prodCast x := by
  rw [prodCast_eq_intersection]
  exact intersection_extensive _ _ _

theorem prodCast_idempotent (x : Behavior) : app prodCast (app prodCast x) = app prodCast x := by
  rw [prodCast_eq_intersection]
  exact intersection_idempotent _ _ _

theorem prodCast_top : app prodCast ⊤ = ⊤ :=
  _root_.le_top.antisymm (prodCast_extensive ⊤)

theorem prodCast_bot : app prodCast ⊥ = Algebra.pair ⊥ ⊥ := by
  apply le_antisymm
  · rw [prodCast_eq_intersection]
    exact intersection_le _root_.bot_le (ProodNatural.pair ⊥ ⊥).fixed.le (prodDisambiguator_pair ⊥ ⊥).le
  · have hl := intersection_right rawProod prodDisambiguator ⊥
    rw [← prodCast_eq_intersection, prodDisambiguator_apply] at hl
    exact (app_mono (app_mono le_rfl _root_.bot_le) _root_.bot_le).trans hl

theorem prodCast_pair_join (a b c d : Behavior) :
    app prodCast (Algebra.pair a b ⊔ Algebra.pair c d) = Algebra.pair (a ⊔ c) (b ⊔ d) := by
  have hp : Algebra.pair a b ⊔ Algebra.pair c d ≤ Algebra.pair (a ⊔ c) (b ⊔ d) :=
    sup_le (app_mono (app_mono le_rfl le_sup_left) le_sup_left)
      (app_mono (app_mono le_rfl le_sup_right) le_sup_right)
  apply le_antisymm ((app_mono le_rfl hp).trans_eq (prodCast_pair _ _))
  have hl := intersection_right rawProod prodDisambiguator (Algebra.pair a b ⊔ Algebra.pair c d)
  rw [← prodCast_eq_intersection] at hl
  have hd := app_mono (le_refl prodDisambiguator)
    (prodCast_extensive (Algebra.pair a b ⊔ Algebra.pair c d))
  rw [prodDisambiguator_apply, sup_app, sup_app, pair_k_apply, pair_k_apply,
    pair_false_apply, pair_false_apply] at hd
  exact hd.trans hl

/-- Every finite constructor join below p is bounded by p's reconstructed pair. -/
theorem prood_constructor_join_le_pair {v p : Behavior}
    (hv : Polynomial.ConstructorJoin proodArity v) (hp : v ≤ p) :
    v ≤ Algebra.pair (app p (Algebra.denote .k)) (app p falseSelector) := by
  induction hv with
  | bot => exact _root_.bot_le
  | @head v i xs hlen heval =>
    have hn : xs.length = 2 := hlen
    cases xs with
    | nil => simp at hn
    | cons a xs =>
      cases xs with
      | nil => simp at hn
      | cons b xs =>
        have hz : xs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hn; omega)
        subst xs
        have he : v = Algebra.pair a b := by
          apply ext
          intro h
          have hh := heval (fun _ => h)
          simpa only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
            List.nil_append, applyList, pair_apply] using hh
        rw [he]
        have ha := app_mono hp (le_refl (Algebra.denote .k : Behavior))
        have hb := app_mono hp (le_refl falseSelector)
        rw [he, pair_k_apply] at ha
        rw [he, pair_false_apply] at hb
        exact app_mono (app_mono le_rfl ha) hb
  | @sup v w hv hw ihv ihw =>
    exact sup_le (ihv (le_sup_left.trans hp)) (ihw (le_sup_right.trans hp))

/-- Proper raw products are bounded by the pair of their projections. -/
theorem rawProod_le_pair {p : Behavior} (hp : p ≤ proodEnvelope) :
    app rawProod p ≤ Algebra.pair (app (app rawProod p) (Algebra.denote .k))
      (app (app rawProod p) falseSelector) := by
  apply Polynomial.Cast.le_of_constructor_joins proodCast
    ((prood_valid_iff p).mpr ((proodErase_le_identity_iff p).mpr hp))
  intro v hv hl
  exact prood_constructor_join_le_pair hv hl

theorem prodCast_fixed_iff (p : Behavior) :
    app prodCast p = p ↔ p = ⊤ ∨ ∃ a b, p = Algebra.pair a b := by
  constructor
  · intro h
    have hf := (intersection_fixed_iff rawProod prodDisambiguator p).mp
      (prodCast_eq_intersection ▸ h)
    have hr : app rawProod p = p := hf.1.antisymm (rawProod_extensive p)
    by_cases hp : p ≤ proodEnvelope
    · have hu := rawProod_le_pair hp
      rw [hr] at hu
      rw [prodDisambiguator_apply] at hf
      exact Or.inr ⟨app p (Algebra.denote .k), app p falseSelector, hu.antisymm hf.2⟩
    · exact Or.inl (hr.symm.trans (rawProod_raise_of_not_le_envelope hp))
  · rintro (rfl | ⟨a, b, rfl⟩)
    · exact prodCast_top
    · exact prodCast_pair a b

theorem prodCast_range (x : Behavior) :
    app prodCast x = ⊤ ∨ app prodCast x =
      Algebra.pair (app (app prodCast x) (Algebra.denote .k)) (app (app prodCast x) falseSelector) := by
  rcases (prodCast_fixed_iff _).mp (prodCast_idempotent x) with h | ⟨a, b, h⟩
  · exact Or.inl h
  · exact Or.inr (by rw [h, pair_k_apply, pair_false_apply])

theorem closure_prodCast : closure prodCast = prodCast := by
  rw [prodCast_eq_intersection]
  exact closure_intersection _ _

theorem prodCast_comp_le_iff (f g : Behavior) :
    Algebra.comp f prodCast ≤ Algebra.comp g prodCast ↔
      app f ⊤ ≤ app g ⊤ ∧ ∀ a b, app f (Algebra.pair a b) ≤ app g (Algebra.pair a b) := by
  rw [comp_le_iff_of_idempotent prodCast f g prodCast_idempotent]
  constructor
  · intro h
    exact ⟨h ⊤ prodCast_top, fun a b => h _ (prodCast_pair a b)⟩
  · rintro ⟨ht, hp⟩ p hf
    rcases (prodCast_fixed_iff p).mp hf with rfl | ⟨a, b, rfl⟩
    · exact ht
    · exact hp a b

end Hstar.Observation.Behavior
