module

public import Hstar.Boox
public import Hstar.TypeIntersection
import Hstar.PolynomialErasure

/-!
# BOX: disambiguated one-field tuples

The finite cast is P BOOX (λe. CI (e I)), where P a d = V (a ⊔ d)
is type intersection, V is least closure, I is identity, and CI x = λf. f x.
Fixed points are exactly TOP and single boxes, including a box containing
BOT. Payloads are reconstructed from the cast output, as for PROD.
The proofs adapt the sibling BooxReview.lean without a build dependency.
-/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Term

def boxDisambiguator : Term := Expr.closeFin
  ((.app (.const .box) (.app (.var 0) (.const .identity)) : Expr (Fin 1)).bindFin)

def boxCast : Term := .app (.app .intersection .rawBoox) .boxDisambiguator

end Hstar.Term

namespace Hstar.Observation.Behavior

def boxDisambiguator : Behavior := Algebra.denote .boxDisambiguator

def boxCast : Behavior := Algebra.denote .boxCast

theorem boxCast_eq_intersection : boxCast = intersection rawBoox boxDisambiguator :=
  intersection_apply _ _

theorem boxDisambiguator_apply (e : Behavior) : app boxDisambiguator e = box (app e (Algebra.denote .identity)) := by
  simp only [boxDisambiguator, Term.boxDisambiguator, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  rfl

theorem boxDisambiguator_box (x : Behavior) : app boxDisambiguator (box x) = box x := by
  rw [boxDisambiguator_apply, box_identity]

theorem boxCast_box (x : Behavior) : app boxCast (box x) = box x := by
  rw [boxCast_eq_intersection, intersection_fixed_iff]
  exact ⟨(rawBoox_box x).le, (boxDisambiguator_box x).le⟩

theorem boxCast_extensive (x : Behavior) : x ≤ app boxCast x := by
  rw [boxCast_eq_intersection]
  exact intersection_extensive _ _ _

theorem boxCast_idempotent (x : Behavior) : app boxCast (app boxCast x) = app boxCast x := by
  rw [boxCast_eq_intersection]
  exact intersection_idempotent _ _ _

theorem boxCast_top : app boxCast ⊤ = ⊤ :=
  _root_.le_top.antisymm (boxCast_extensive ⊤)

theorem boxCast_bot : app boxCast ⊥ = box ⊥ := by
  apply le_antisymm
  · rw [boxCast_eq_intersection]
    exact intersection_le _root_.bot_le (rawBoox_box ⊥).le (boxDisambiguator_box ⊥).le
  · have hl := intersection_right rawBoox boxDisambiguator ⊥
    rw [← boxCast_eq_intersection, boxDisambiguator_apply] at hl
    exact (app_mono le_rfl _root_.bot_le).trans hl

theorem boxCast_box_join (x y : Behavior) :
    app boxCast (box x ⊔ box y) = box (x ⊔ y) := by
  have hp : box x ⊔ box y ≤ box (x ⊔ y) :=
    sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right)
  apply le_antisymm ((app_mono le_rfl hp).trans_eq (boxCast_box _))
  have hl := intersection_right rawBoox boxDisambiguator (box x ⊔ box y)
  rw [← boxCast_eq_intersection] at hl
  have hd := app_mono (le_refl boxDisambiguator) (boxCast_extensive (box x ⊔ box y))
  rw [boxDisambiguator_apply, sup_app, box_identity, box_identity] at hd
  exact hd.trans hl

/-- Every finite join of one-field constructors lies below reconstruction. -/
theorem boox_constructor_join_le_box {v p : Behavior}
    (hv : Polynomial.ConstructorJoin booxArity v) (hp : v ≤ p) :
    v ≤ box (app p (Algebra.denote .identity)) := by
  induction hv with
  | bot => exact _root_.bot_le
  | @head v i xs hlen heval =>
    have hn : xs.length = 1 := hlen
    cases xs with
    | nil => simp at hn
    | cons x xs =>
      have hz : xs = [] := List.length_eq_zero_iff.mp (by
        simp only [List.length_cons] at hn
        omega)
      subst xs
      have he : v = box x := by
        apply Observation.Behavior.ext
        intro f
        have hh := heval (fun _ => f)
        simpa only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons,
          List.reverse_nil, List.nil_append, applyList, box_apply] using hh
      rw [he]
      have hx := app_mono hp (le_refl (Algebra.denote .identity : Behavior))
      rw [he, box_identity] at hx
      exact app_mono le_rfl hx
  | @sup v w hv hw ihv ihw =>
    exact sup_le (ihv (le_sup_left.trans hp)) (ihw (le_sup_right.trans hp))

theorem rawBoox_le_box {e : Behavior} (h : Polynomial.Valid booxArity e) :
    app rawBoox e ≤ box (app (app rawBoox e) (Algebra.denote .identity)) := by
  apply Polynomial.Cast.le_of_constructor_joins (Polynomial.cast booxArity) h
  intro v hv hl
  exact boox_constructor_join_le_box hv hl

theorem boxCast_fixed_iff (e : Behavior) :
    app boxCast e = e ↔ e = ⊤ ∨ ∃ x, e = box x := by
  constructor
  · intro h
    have hf := (intersection_fixed_iff rawBoox boxDisambiguator e).mp
      (boxCast_eq_intersection ▸ h)
    have hr : app rawBoox e = e := hf.1.antisymm (rawBoox_extensive e)
    by_cases he : Polynomial.Valid booxArity e
    · have hu := rawBoox_le_box he
      rw [hr] at hu
      rw [boxDisambiguator_apply] at hf
      exact Or.inr ⟨app e (Algebra.denote .identity), hu.antisymm hf.2⟩
    · exact Or.inl (hr.symm.trans ((Polynomial.cast booxArity).rejects_invalid e he))
  · rintro (rfl | ⟨x, rfl⟩)
    · exact boxCast_top
    · exact boxCast_box x

theorem boxCast_range (e : Behavior) :
    app boxCast e = ⊤ ∨ app boxCast e =
      box (app (app boxCast e) (Algebra.denote .identity)) := by
  rcases (boxCast_fixed_iff _).mp (boxCast_idempotent e) with h | ⟨x, h⟩
  · exact Or.inl h
  · exact Or.inr (by rw [h, box_identity])

theorem closure_boxCast : closure boxCast = boxCast := by
  rw [boxCast_eq_intersection]
  exact closure_intersection _ _

theorem boxCast_comp_le_iff (f g : Behavior) :
    Algebra.comp f boxCast ≤ Algebra.comp g boxCast ↔
      app f ⊤ ≤ app g ⊤ ∧ ∀ x, app f (box x) ≤ app g (box x) := by
  rw [comp_le_iff_of_idempotent boxCast f g boxCast_idempotent]
  constructor
  · intro h
    exact ⟨h ⊤ boxCast_top, fun x => h _ (boxCast_box x)⟩
  · rintro ⟨ht, hb⟩ e hf
    rcases (boxCast_fixed_iff e).mp hf with rfl | ⟨x, rfl⟩
    · exact ht
    · exact hb x

end Hstar.Observation.Behavior
