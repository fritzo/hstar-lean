module

public import Hstar.Semi.Candidate
import Hstar.Semi
import Hstar.TypeIntersection
import Mathlib.Order.BoundedOrder.Lattice

/-! # UNIT: the finite closure with inhabitants I and TOP -/

@[expose] public section

namespace Hstar.Term

def unitCast : Term := .join .semiCandidate (.app .j .identity)

end Hstar.Term

namespace Hstar.Observation.Behavior

def unitCast : Behavior := Algebra.denote .unitCast

theorem unitCast_apply (x : Behavior) :
    app unitCast x = app semiCandidate x ⊔ (Algebra.denote .identity ⊔ x) := by
  change app ((Algebra.denote .semiCandidate : Behavior) ⊔
    app (Algebra.denote .j) (Algebra.denote .identity)) x = _
  rw [sup_app, denote_semiCandidate, j_apply]

theorem unitCast_extensive (x : Behavior) : x ≤ app unitCast x := by
  rw [unitCast_apply]
  exact le_sup_right.trans le_sup_right

theorem join_identity_le_unitCast :
    app (Algebra.denote .j) (Algebra.denote .identity) ≤ unitCast := by
  apply Algebra.le_of_app_le
  intro x
  change app (app (Algebra.denote .j) (Algebra.denote .identity)) x ≤ app unitCast x
  rw [j_apply, unitCast_apply]
  exact le_sup_right

theorem unitCast_identity : app unitCast (Algebra.denote .identity) = Algebra.denote .identity := by
  rw [unitCast_apply, semiCandidate_identity, sup_idem, sup_idem]

theorem unitCast_top : app unitCast ⊤ = ⊤ :=
  _root_.le_top.antisymm (unitCast_extensive ⊤)

theorem unitCast_bot : app unitCast ⊥ = Algebra.denote .identity := by
  rw [unitCast_apply, semiCandidate_bot, sup_bot_eq, bot_sup_eq]

theorem unitCast_range (x : Behavior) :
    app unitCast x = Algebra.denote .identity ∨ app unitCast x = ⊤ := by
  rcases semiCandidate_range x with h | h | h
  · have hx : x = ⊥ := _root_.bot_le.antisymm' (h ▸ semiCandidate_extensive x)
    exact Or.inl (hx ▸ unitCast_bot)
  · have hx : x ≤ Algebra.denote .identity := h ▸ semiCandidate_extensive x
    exact Or.inl (by rw [unitCast_apply, h, sup_eq_left.mpr hx, sup_idem])
  · exact Or.inr (by rw [unitCast_apply, h, top_sup_eq])

theorem unitCast_fixed_iff (x : Behavior) :
    app unitCast x = x ↔ x = Algebra.denote .identity ∨ x = ⊤ := by
  constructor
  · intro h
    simpa only [h] using unitCast_range x
  · rintro (rfl | rfl)
    · exact unitCast_identity
    · exact unitCast_top

theorem unitCast_idempotent (x : Behavior) : app unitCast (app unitCast x) = app unitCast x :=
  (unitCast_fixed_iff _).mpr (unitCast_range x)

theorem closure_unitCast : closure unitCast = unitCast := by
  apply ext
  intro x
  exact (closure_le _ (unitCast_extensive x) (unitCast_idempotent x).le).antisymm
    ((app_mono le_rfl (le_closure unitCast x)).trans (map_closure_le _ _))

theorem unitCast_comp_le_iff (f g : Behavior) :
    Algebra.comp f unitCast ≤ Algebra.comp g unitCast ↔
      app f ⊤ ≤ app g ⊤ ∧
      app f (Algebra.denote .identity) ≤ app g (Algebra.denote .identity) := by
  rw [comp_le_iff_of_idempotent unitCast f g unitCast_idempotent]
  constructor
  · intro h
    exact ⟨h ⊤ unitCast_top, h _ unitCast_identity⟩
  · rintro ⟨ht, hi⟩ x hx
    rcases (unitCast_fixed_iff x).mp hx with rfl | rfl
    · exact hi
    · exact ht

end Hstar.Observation.Behavior
