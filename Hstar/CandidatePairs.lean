module

public import Hstar.Algebra
public import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BoundedOrder.Lattice

/-!
# Admissible pairs for the candidate constructor

All results here are conditional on an ordered extensional combinatory
algebra. They establish the elementary soundness obligations of the Z3
candidate, correcting the orientation of its copy/join base pair.
-/

@[expose] public section

namespace Hstar

namespace Term

/-- Join two arguments before passing them to f: λf x y. f (x ⊔ y). -/
def joinArgs : Term := Expr.close (Expr.abstract (Expr.abstract (Expr.abstract
  (.app (.var (some (some none)))
    (.app (.app (.const .j) (.var (some none))) (.var none))))))

/-- Precomposition: CB f g x = g (f x). -/
def cb : Term := .app .c .b

end Term

namespace Algebra

variable {D : Type*} [SemilatticeSup D] [OrderedAlgebra D]

@[simp] theorem joinArgs_apply (f x y : D) :
    denote .joinArgs ⬝ f ⬝ x ⬝ y = f ⬝ (x ⊔ y) := by
  simp only [Term.joinArgs, denote_close, abstract_apply, eval, extend, j_apply]

@[simp] theorem cb_apply (f g x : D) : denote .cb ⬝ f ⬝ g ⬝ x = g ⬝ (f ⬝ x) := by
  change denote .c ⬝ denote .b ⬝ f ⬝ g ⬝ x = _
  rw [c_apply, b_apply]

theorem admissible_identity : Admissible (denote (.identity : Term) : D) (denote .identity) := by
  rw [admissible_iff]
  intro x
  simp only [identity_apply, le_refl]

/-- Composition of two admissible retraction/section pairs remains admissible. -/
theorem admissible_comp {r t r' t' : D} (h : Admissible r t) (h' : Admissible r' t') :
    Admissible (comp r r') (comp t' t) := by
  rw [admissible_iff] at h h' ⊢
  intro x
  simp only [comp_apply]
  exact (app_mono le_rfl (h' (t ⬝ x))).trans (h x)

/-- Postcomposition lifts admissibility to function results. -/
theorem admissible_post {r t : D} (h : Admissible r t) :
    Admissible (denote .b ⬝ r) (denote .b ⬝ t) := by
  rw [admissible_iff] at h ⊢
  intro f
  apply le_of_app_le
  intro x
  simpa only [b_apply] using h (f ⬝ x)

/-- Precomposition reverses the two components when lifting to function arguments. -/
theorem admissible_pre {r t : D} (h : Admissible r t) :
    Admissible (denote .cb ⬝ t) (denote .cb ⬝ r) := by
  rw [admissible_iff] at h ⊢
  intro f
  apply le_of_app_le
  intro x
  simpa only [cb_apply] using app_mono (le_refl f) (h x)

theorem comp_exchange_exchange : comp (denote (.c : Term) : D) (denote .c) =
    denote .identity := by
  apply ext
  intro f
  apply ext
  intro x
  apply ext
  intro y
  simp only [comp_apply, c_apply, identity_apply]

theorem admissible_exchange : Admissible (denote (.c : Term) : D) (denote .c) :=
  comp_exchange_exchange.le

/-- The admissible orientation is (copy, joinArgs), not (joinArgs, copy). -/
theorem comp_copy_join : comp (denote (.w : Term) : D) (denote .joinArgs) =
    denote .identity := by
  apply ext
  intro f
  apply ext
  intro x
  simp only [comp_apply, w_apply, joinArgs_apply, sup_idem, identity_apply]

theorem admissible_copy_join : Admissible (denote (.w : Term) : D) (denote .joinArgs) :=
  comp_copy_join.le

/-- The Z3 orientation fails in every nontrivial bounded ordered algebra. -/
theorem not_admissible_join_copy [BoundedOrder D] [Nontrivial D] :
    ¬ Admissible (denote (.joinArgs : Term) : D) (denote .w) := by
  intro h
  have hf := (admissible_iff _ _).mp h (denote .k)
  have hxy := app_mono (app_mono hf (le_refl (⊥ : D))) (le_refl (⊤ : D))
  have htb : (⊤ : D) ≤ ⊥ := by
    simpa only [joinArgs_apply, w_apply, k_apply, bot_sup_eq] using hxy
  exact not_le_of_gt bot_lt_top htb

end Algebra
end Hstar
