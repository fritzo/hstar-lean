module

public import Hstar.DataConstructors
public import Hstar.ADefinable
public import Hstar.SemiJoin
public import Hstar.PolynomialCasts
import Hstar.AApplications
import Hstar.BinarySelectors
import Hstar.ConjugationCompleteness
import Hstar.Semi
import Hstar.SemiRepair
import Hstar.PolynomialErasure

/-! The raw polymorphic Boolean cast is already a closure. -/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Term

def booolTransport : Term := Expr.closeFin
  ((.app (.var 4) (.app (.app (.var 2) (.app (.var 3) (.var 1)))
    (.app (.var 3) (.var 0))) : Expr (Fin 5)).bindFin.bindFin.bindFin.bindFin.bindFin)

def rawBoool : Term := .app .aConstructor .booolTransport

def leftSlice : Term := Expr.closeFin
  ((.app (.app (.var 1) (.var 0)) (.const .bottom) : Expr (Fin 2)).bindFin.bindFin)

def rightSlice : Term := Expr.closeFin
  ((.app (.app (.var 1) (.const .bottom)) (.var 0) : Expr (Fin 2)).bindFin.bindFin)

end Hstar.Term

namespace Hstar.Observation.Behavior

def booolTransport (r s : Behavior) : Behavior := app (app (Algebra.denote .booolTransport) r) s

def rawBoool : Behavior := Algebra.denote .rawBoool

def leftSlice (f : Behavior) : Behavior := app (Algebra.denote .leftSlice) f

def rightSlice (f : Behavior) : Behavior := app (Algebra.denote .rightSlice) f


theorem booolTransport_apply (r s f x y : Behavior) :
    app (app (app (booolTransport r s) f) x) y = app r (app (app f (app s x)) (app s y)) := by
  simp only [booolTransport, Term.booolTransport, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  rfl

theorem leftSlice_apply (f x : Behavior) : app (leftSlice f) x = app (app f x) ⊥ := by
  simp only [leftSlice, Term.leftSlice, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero, denote_bottom]
  rfl

theorem rightSlice_apply (f x : Behavior) : app (rightSlice f) x = app (app f ⊥) x := by
  simp only [rightSlice, Term.rightSlice, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero, denote_bottom]
  rfl

theorem rawBoool_le_iff (f z : Behavior) :
    app rawBoool f ≤ z ↔ ∀ r s : Behavior, Algebra.Admissible r s → app (booolTransport r s) f ≤ z := by
  exact aConstructor_head_le_iff (Algebra.denote .booolTransport) [f] z

theorem booolTransport_le_raw {r s : Behavior} (h : Algebra.Admissible r s) (f : Behavior) :
    app (booolTransport r s) f ≤ app rawBoool f :=
  (rawBoool_le_iff f _).mp le_rfl r s h

theorem booolTransport_identity (f : Behavior) :
    app (booolTransport (Algebra.denote .identity) (Algebra.denote .identity)) f = f := by
  apply ext
  intro x
  apply ext
  intro y
  rw [booolTransport_apply, identity_apply, identity_apply, identity_apply]

theorem rawBoool_extensive (f : Behavior) : f ≤ app rawBoool f := by
  have h := booolTransport_le_raw Algebra.admissible_identity f
  rwa [booolTransport_identity] at h

theorem booolTransport_comp (r s t u f : Behavior) :
    app (booolTransport r s) (app (booolTransport t u) f) =
      app (booolTransport (Algebra.comp r t) (Algebra.comp u s)) f := by
  apply ext
  intro x
  apply ext
  intro y
  rw [booolTransport_apply, booolTransport_apply, booolTransport_apply]
  simp only [comp_apply]

theorem rawBoool_bot : app rawBoool ⊥ = ⊥ := by
  apply le_antisymm ?_ _root_.bot_le
  apply (rawBoool_le_iff _ _).mpr
  intro r s hadm
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro y
  change app (app (app (booolTransport r s) ⊥) x) y ≤ app (app (⊥ : Behavior) x) y
  rw [booolTransport_apply, bot_apply, bot_apply, admissible_strict hadm, bot_apply, bot_apply]

theorem rawBoool_top : app rawBoool ⊤ = ⊤ :=
  _root_.le_top.antisymm (rawBoool_extensive ⊤)

theorem rawBoool_le_join {f : Behavior} (hf : f ≤ Algebra.denote .j) :
    app rawBoool f ≤ Algebra.denote .j := by
  apply (rawBoool_le_iff _ _).mpr
  intro r s hadm
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro y
  change app (app (app (booolTransport r s) f) x) y ≤ app (app (Algebra.denote .j) x) y
  rw [booolTransport_apply, j_apply]
  have h := app_mono (app_mono hf (le_refl (app s x))) (le_refl (app s y))
  rw [j_apply] at h
  exact (app_mono le_rfl h).trans
    ((app_mono le_rfl (sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right))).trans
      ((Algebra.admissible_iff r s).mp hadm (x ⊔ y)))

theorem semi_diagonal_le_rawBoool (f : Behavior) :
    app semiCandidate (app (Algebra.denote .w) f) ≤ app (Algebra.denote .w) (app rawBoool f) := by
  rw [← semiStep_eq_semiCandidate]
  apply (semiStep_le_iff _ _).mpr
  intro p hp
  apply Algebra.le_of_app_le
  intro x
  change app (Algebra.comp p.1 (Algebra.comp (app (Algebra.denote .w) f) p.2)) x ≤
    app (app (Algebra.denote .w) (app rawBoool f)) x
  rw [comp_apply, comp_apply, selectorDiagonal_apply, selectorDiagonal_apply]
  have h := app_mono (app_mono (booolTransport_le_raw hp.admissible f) (le_refl x)) (le_refl x)
  rwa [booolTransport_apply] at h

theorem rawBoool_raise {f : Behavior} (hf : ¬ f ≤ Algebra.denote .j) : app rawBoool f = ⊤ := by
  have hd : ¬ app (Algebra.denote .w) f ≤ Algebra.denote .identity :=
    fun h => hf ((diagonal_le_identity_iff f).mp h)
  have h := semi_diagonal_le_rawBoool f
  rw [semiCandidate_raise hd] at h
  have hb := app_mono h (le_refl (⊥ : Behavior))
  rw [top_apply, selectorDiagonal_apply] at hb
  apply _root_.le_top.antisymm
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro y
  change app (app ⊤ x) y ≤ app (app (app rawBoool f) x) y
  rw [top_apply, top_apply]
  exact hb.trans (app_mono (app_mono le_rfl _root_.bot_le) _root_.bot_le)

theorem leftSlice_le_identity {f : Behavior} (hf : f ≤ Algebra.denote .j) :
    leftSlice f ≤ Algebra.denote .identity := by
  apply Algebra.le_of_app_le
  intro x
  change app (leftSlice f) x ≤ app (Algebra.denote .identity) x
  rw [leftSlice_apply, identity_apply]
  have h := app_mono (app_mono hf (le_refl x)) (le_refl (⊥ : Behavior))
  simpa only [j_apply, sup_bot_eq] using h

theorem rightSlice_le_identity {f : Behavior} (hf : f ≤ Algebra.denote .j) :
    rightSlice f ≤ Algebra.denote .identity := by
  apply Algebra.le_of_app_le
  intro x
  change app (rightSlice f) x ≤ app (Algebra.denote .identity) x
  rw [rightSlice_apply, identity_apply]
  have h := app_mono (app_mono hf (le_refl (⊥ : Behavior))) (le_refl x)
  simpa only [j_apply, bot_sup_eq] using h

theorem semi_leftSlice_le_rawBoool (f : Behavior) :
    app semiCandidate (leftSlice f) ≤ leftSlice (app rawBoool f) := by
  rw [← semiStep_eq_semiCandidate]
  apply (semiStep_le_iff _ _).mpr
  intro p hp
  apply Algebra.le_of_app_le
  intro x
  change app (Algebra.comp p.1 (Algebra.comp (leftSlice f) p.2)) x ≤
    app (leftSlice (app rawBoool f)) x
  rw [comp_apply, comp_apply, leftSlice_apply, leftSlice_apply]
  have h := app_mono (app_mono (booolTransport_le_raw hp.admissible f) (le_refl x))
    (le_refl (⊥ : Behavior))
  rw [booolTransport_apply] at h
  exact (app_mono le_rfl (app_mono le_rfl _root_.bot_le)).trans h

theorem semi_rightSlice_le_rawBoool (f : Behavior) :
    app semiCandidate (rightSlice f) ≤ rightSlice (app rawBoool f) := by
  rw [← semiStep_eq_semiCandidate]
  apply (semiStep_le_iff _ _).mpr
  intro p hp
  apply Algebra.le_of_app_le
  intro x
  change app (Algebra.comp p.1 (Algebra.comp (rightSlice f) p.2)) x ≤
    app (rightSlice (app rawBoool f)) x
  rw [comp_apply, comp_apply, rightSlice_apply, rightSlice_apply]
  have h := app_mono (app_mono (booolTransport_le_raw hp.admissible f) (le_refl (⊥ : Behavior)))
    (le_refl x)
  rw [booolTransport_apply] at h
  exact (app_mono le_rfl (app_mono (app_mono le_rfl _root_.bot_le) le_rfl)).trans h

theorem k_le_rawBoool {f : Behavior} (hf : f ≤ Algebra.denote .j) (hl : leftSlice f ≠ ⊥) :
    Algebra.denote .k ≤ app rawBoool f := by
  have h := semi_leftSlice_le_rawBoool f
  rw [semiCandidate_eq_identity_of_le hl (leftSlice_le_identity hf)] at h
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro y
  change app (app (Algebra.denote .k) x) y ≤ app (app (app rawBoool f) x) y
  rw [k_apply]
  have hx := app_mono h (le_refl x)
  rw [identity_apply, leftSlice_apply] at hx
  exact hx.trans (app_mono le_rfl _root_.bot_le)

theorem false_le_rawBoool {f : Behavior} (hf : f ≤ Algebra.denote .j) (hr : rightSlice f ≠ ⊥) :
    falseSelector ≤ app rawBoool f := by
  have h := semi_rightSlice_le_rawBoool f
  rw [semiCandidate_eq_identity_of_le hr (rightSlice_le_identity hf)] at h
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro y
  change app (app falseSelector x) y ≤ app (app (app rawBoool f) x) y
  rw [falseSelector_apply]
  have hy := app_mono h (le_refl y)
  rw [identity_apply, rightSlice_apply] at hy
  exact hy.trans (app_mono (app_mono le_rfl _root_.bot_le) le_rfl)

theorem rawBoool_le_k {f : Behavior} (hf : f ≤ Algebra.denote .j) (hr : rightSlice f = ⊥) :
    app rawBoool f ≤ Algebra.denote .k := by
  apply (rawBoool_le_iff _ _).mpr
  intro r s hadm
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro y
  change app (app (app (booolTransport r s) f) x) y ≤ app (app (Algebra.denote .k) x) y
  rw [booolTransport_apply, k_apply, selector_split hf]
  have hz : app (app f ⊥) (app s y) = ⊥ := by rw [← rightSlice_apply, hr, bot_apply]
  rw [hz, sup_bot_eq]
  have h := app_mono (app_mono hf (le_refl (app s x))) (le_refl (⊥ : Behavior))
  rw [j_apply, sup_bot_eq] at h
  exact (app_mono le_rfl h).trans ((Algebra.admissible_iff r s).mp hadm x)

theorem rawBoool_le_false {f : Behavior} (hf : f ≤ Algebra.denote .j) (hl : leftSlice f = ⊥) :
    app rawBoool f ≤ falseSelector := by
  apply (rawBoool_le_iff _ _).mpr
  intro r s hadm
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro y
  change app (app (app (booolTransport r s) f) x) y ≤ app (app falseSelector x) y
  rw [booolTransport_apply, falseSelector_apply, selector_split hf]
  have hz : app (app f (app s x)) ⊥ = ⊥ := by rw [← leftSlice_apply, hl, bot_apply]
  rw [hz, bot_sup_eq]
  have h := app_mono (app_mono hf (le_refl (⊥ : Behavior))) (le_refl (app s y))
  rw [j_apply, bot_sup_eq] at h
  exact (app_mono le_rfl h).trans ((Algebra.admissible_iff r s).mp hadm y)

end Hstar.Observation.Behavior

namespace Hstar.Observation.Behavior

theorem k_le_join : (Algebra.denote .k : Behavior) ≤ Algebra.denote .j := by
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro y
  change app (app (Algebra.denote .k) x) y ≤ app (app (Algebra.denote .j) x) y
  rw [k_apply, j_apply]
  exact le_sup_left

theorem false_le_join : falseSelector ≤ Algebra.denote .j := by
  apply Algebra.le_of_app_le
  intro x
  apply Algebra.le_of_app_le
  intro y
  change app (app falseSelector x) y ≤ app (app (Algebra.denote .j) x) y
  rw [falseSelector_apply, j_apply]
  exact le_sup_right

theorem k_sup_false : (Algebra.denote .k : Behavior) ⊔ falseSelector = Algebra.denote .j := by
  apply ext
  intro x
  apply ext
  intro y
  rw [sup_app, sup_app, k_apply, falseSelector_apply, j_apply]

theorem rawBoool_k : app rawBoool (Algebra.denote .k) = Algebra.denote .k := by
  apply le_antisymm ?_ (rawBoool_extensive _)
  apply rawBoool_le_k k_le_join
  apply ext
  intro x
  rw [rightSlice_apply, k_apply, bot_apply]

theorem rawBoool_false : app rawBoool falseSelector = falseSelector := by
  apply le_antisymm ?_ (rawBoool_extensive _)
  apply rawBoool_le_false false_le_join
  apply ext
  intro x
  rw [leftSlice_apply, falseSelector_apply, bot_apply]

theorem rawBoool_join : app rawBoool (Algebra.denote .j) = Algebra.denote .j :=
  (rawBoool_le_join le_rfl).antisymm (rawBoool_extensive _)

/-- Exactly the five ambiguous Boolean values occur in the raw cast's range. -/
theorem rawBoool_range (f : Behavior) :
    app rawBoool f = ⊥ ∨ app rawBoool f = Algebra.denote .k ∨
      app rawBoool f = falseSelector ∨ app rawBoool f = Algebra.denote .j ∨
      app rawBoool f = ⊤ := by
  by_cases hf : f ≤ Algebra.denote .j
  · by_cases hl : leftSlice f = ⊥
    · by_cases hr : rightSlice f = ⊥
      · have hz : f = ⊥ := by
          apply ext
          intro x
          apply ext
          intro y
          rw [selector_split hf, ← leftSlice_apply, ← rightSlice_apply, hl, hr,
            bot_apply, bot_apply, sup_idem]
        subst f
        exact Or.inl rawBoool_bot
      · exact Or.inr (Or.inr (Or.inl
          ((rawBoool_le_false hf hl).antisymm (false_le_rawBoool hf hr))))
    · by_cases hr : rightSlice f = ⊥
      · exact Or.inr (Or.inl ((rawBoool_le_k hf hr).antisymm (k_le_rawBoool hf hl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ((rawBoool_le_join hf).antisymm (by
            rw [← k_sup_false]
            exact sup_le (k_le_rawBoool hf hl) (false_le_rawBoool hf hr))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (rawBoool_raise hf))))

theorem rawBoool_fixed_iff (f : Behavior) :
    app rawBoool f = f ↔ f = ⊥ ∨ f = Algebra.denote .k ∨ f = falseSelector ∨
      f = Algebra.denote .j ∨ f = ⊤ := by
  constructor
  · intro h
    simpa only [h] using rawBoool_range f
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact rawBoool_bot
    · exact rawBoool_k
    · exact rawBoool_false
    · exact rawBoool_join
    · exact rawBoool_top

theorem rawBoool_idempotent (f : Behavior) : app rawBoool (app rawBoool f) = app rawBoool f :=
  (rawBoool_fixed_iff _).mpr (rawBoool_range f)

/-- The V wrapper in pomagma's BOOOL definition adds nothing. -/
theorem closure_rawBoool : closure rawBoool = rawBoool := by
  apply ext
  intro f
  apply le_antisymm
  · exact closure_le rawBoool (rawBoool_extensive f) (rawBoool_idempotent f).le
  · exact (app_mono le_rfl (le_closure rawBoool f)).trans (map_closure_le rawBoool f)

end Hstar.Observation.Behavior

namespace Hstar.Observation.Behavior

theorem rawBoool_sup_fixed {x y : Behavior} (hx : app rawBoool x = x) (hy : app rawBoool y = y) :
    app rawBoool (x ⊔ y) = x ⊔ y := by
  have hfk : falseSelector ⊔ (Algebra.denote .k : Behavior) = Algebra.denote .j := by
    rw [sup_comm, k_sup_false]
  have hkj : (Algebra.denote .k : Behavior) ⊔ Algebra.denote .j = Algebra.denote .j :=
    sup_eq_right.mpr k_le_join
  have hfj : falseSelector ⊔ Algebra.denote .j = Algebra.denote .j := sup_eq_right.mpr false_le_join
  have hjk : (Algebra.denote .j : Behavior) ⊔ Algebra.denote .k = Algebra.denote .j :=
    sup_eq_left.mpr k_le_join
  have hjf : (Algebra.denote .j : Behavior) ⊔ falseSelector = Algebra.denote .j := sup_eq_left.mpr false_le_join
  rcases (rawBoool_fixed_iff x).mp hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases (rawBoool_fixed_iff y).mp hy with rfl | rfl | rfl | rfl | rfl <;>
    simp only [bot_sup_eq, sup_bot_eq, top_sup_eq, sup_top_eq, sup_idem,
      k_sup_false, hfk, hkj, hfj, hjk, hjf, rawBoool_bot, rawBoool_k, rawBoool_false,
      rawBoool_join, rawBoool_top]

theorem rawBoool_preservesJoin : PreservesJoin rawBoool := by
  intro f g
  apply le_antisymm
  · have h : f ⊔ g ≤ app rawBoool f ⊔ app rawBoool g :=
      sup_le_sup (rawBoool_extensive f) (rawBoool_extensive g)
    exact (app_mono le_rfl h).trans_eq
      (rawBoool_sup_fixed (rawBoool_idempotent f) (rawBoool_idempotent g))
  · exact sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right)

/-- BOOOL implements the two-constructor signature with no payload fields. -/
def booolCast : Polynomial.Cast (fun _ : Fin 2 => 0) where
  raw := rawBoool
  transport := booolTransport
  transport_apply := by
    intro r s f env
    change app (app (app (booolTransport r s) f) (env 1)) (env 0) =
      app r (app (app f (app s (env 1))) (app s (env 0)))
    exact booolTransport_apply _ _ _ _ _
  head_le_iff := by
    intro f xs z
    exact aConstructor_head_le_iff (Algebra.denote .booolTransport) (f :: xs) z

/-- The diagonal erasure W of BOOOL is exactly SEMI of the source diagonal. -/
theorem booolErase_rawBoool (f : Behavior) :
    app (Algebra.denote .w) (app rawBoool f) =
      app semiCandidate (app (Algebra.denote .w) f) := by
  have he (g : Behavior) :
      Polynomial.erase (fun _ : Fin 2 => 0) g = app (Algebra.denote .w) g := by
    apply ext
    intro z
    rw [Polynomial.erase_apply, selectorDiagonal_apply]
    rfl
  simpa only [he, booolCast] using booolCast.erase_raw f

theorem rawBoool_is_closure : (Algebra.denote .identity : Behavior) ≤ rawBoool ∧
    Algebra.comp rawBoool rawBoool = rawBoool := by
  constructor
  · apply Algebra.le_of_app_le
    intro f
    exact (Algebra.identity_apply f).le.trans (rawBoool_extensive f)
  · apply ext
    intro f
    rw [comp_apply, rawBoool_idempotent]

end Hstar.Observation.Behavior
