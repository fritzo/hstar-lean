module

public import Hstar.TypeClosure
public import Hstar.TypeIntersection
public import Mathlib.Data.Set.Operations
import Hstar.AdjointPairs
import Hstar.Div

/-!
# Composition and ranges of closure casts

All statements concern concrete contextual behaviors. A closure is an
extensive idempotent function. `comp a b` means λx. a (b x), `arrow a b`
means λf x. b (f (a x)), and `intersection a b` is V (a ⊔ b), where V is
the least-closure operator and ⊔ is binary join. DIV is the greatest strict
function; strict means sending bottom to bottom.
-/

@[expose] public section

namespace Hstar.TypeConstruction

open Observation (Behavior)
open Observation.Behavior

theorem IsClosure.top_fixed {a : Behavior} (ha : IsClosure a) : app a ⊤ = ⊤ :=
  _root_.le_top.antisymm (ha.extensive ⊤)

theorem IsClosure.mem_range_iff {a x : Behavior} (ha : IsClosure a) :
    x ∈ Set.range (app a) ↔ app a x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ha.idempotent y
  · intro hx
    exact ⟨x, hx⟩

theorem IsClosure.comp_eq_left_iff {a b : Behavior} (ha : IsClosure a)
    (hb : IsClosure b) : Algebra.comp a b = a ↔ b ≤ a := by
  constructor
  · intro h
    apply Observation.Behavior.le_of_app_le
    intro x
    have he := congrArg (fun f => app f x) h
    rw [Observation.Behavior.comp_apply] at he
    exact (ha.extensive (app b x)).trans_eq he
  · intro h
    apply ext
    intro x
    rw [Observation.Behavior.comp_apply]
    exact ((app_mono le_rfl (app_mono h le_rfl)).trans_eq (ha.idempotent x)).antisymm
      (app_mono le_rfl (hb.extensive x))

theorem IsClosure.comp_eq_right_iff {a b : Behavior} (ha : IsClosure a)
    (hb : IsClosure b) : Algebra.comp b a = a ↔ b ≤ a := by
  constructor
  · intro h
    apply Observation.Behavior.le_of_app_le
    intro x
    exact (app_mono le_rfl (ha.extensive x)).trans_eq
      (by simpa only [Observation.Behavior.comp_apply] using congrArg (fun f => app f x) h)
  · intro h
    apply ext
    intro x
    rw [Observation.Behavior.comp_apply]
    exact ((app_mono h le_rfl).trans_eq (ha.idempotent x)).antisymm
      (hb.extensive (app a x))

theorem IsClosure.range_subset_iff {a b : Behavior} (ha : IsClosure a)
    (hb : IsClosure b) : Set.range (app a) ⊆ Set.range (app b) ↔ b ≤ a := by
  constructor
  · intro h
    apply Observation.Behavior.le_of_app_le
    intro x
    have hx := (hb.mem_range_iff).mp (h ⟨x, rfl⟩)
    exact (app_mono le_rfl (ha.extensive x)).trans_eq hx
  · intro h x hx
    rw [hb.mem_range_iff]
    have hx := ha.mem_range_iff.mp hx
    exact ((app_mono h le_rfl).trans_eq hx).antisymm (hb.extensive x)

theorem IsClosure.comp_div {a : Behavior} (ha : IsClosure a) (hs : app a ⊥ = ⊥) :
    Algebra.comp a div = div := by
  apply ext
  intro x
  rw [Observation.Behavior.comp_apply]
  rcases div_range x with hx | hx
  · rw [hx, hs]
  · rw [hx, ha.top_fixed]

theorem IsClosure.div_comp {a : Behavior} (ha : IsClosure a) (hs : app a ⊥ = ⊥) :
    Algebra.comp div a = div := by
  have h := (le_div_iff_strict a).mpr hs
  apply ext
  intro x
  rw [Observation.Behavior.comp_apply]
  exact ((app_mono le_rfl (app_mono h le_rfl)).trans_eq (div_idempotent x)).antisymm
    (app_mono le_rfl (ha.extensive x))

theorem arrow_comp (a b c d : Behavior) :
    Algebra.comp (TypeConstruction.arrow a b) (TypeConstruction.arrow c d) = arrow (Algebra.comp c a) (Algebra.comp b d) := by
  apply ext
  intro f
  apply ext
  intro x
  simp only [Observation.Behavior.comp_apply, arrow_apply]

theorem IsClosure.arrow_comp_eq {a b c d : Behavior}
    (ha : IsClosure a) (hb : IsClosure b) (hc : IsClosure c) (hd : IsClosure d)
    (hac : Set.range (app a) ⊆ Set.range (app c))
    (hbd : Set.range (app b) ⊆ Set.range (app d)) :
    Algebra.comp (TypeConstruction.arrow a b) (TypeConstruction.arrow c d) = TypeConstruction.arrow a b := by
  rw [arrow_comp, (ha.comp_eq_right_iff hc).mpr ((ha.range_subset_iff hc).mp hac),
    (hb.comp_eq_left_iff hd).mpr ((hb.range_subset_iff hd).mp hbd)]

theorem arrow_mono {a₁ a₂ b₁ b₂ : Behavior} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    arrow a₁ b₁ ≤ arrow a₂ b₂ := by
  apply Observation.Behavior.le_of_app_le
  intro f
  apply Observation.Behavior.le_of_app_le
  intro x
  simp only [arrow_apply]
  exact app_mono hb (app_mono le_rfl (app_mono ha le_rfl))

theorem IsClosure.arrow_range_covariant {a₁ a₂ b : Behavior}
    (ha₁ : IsClosure a₁) (ha₂ : IsClosure a₂) (hb : IsClosure b)
    (h : Set.range (app a₁) ⊆ Set.range (app a₂)) :
    Set.range (app (TypeConstruction.arrow a₁ b)) ⊆ Set.range (app (TypeConstruction.arrow a₂ b)) :=
  ((ha₁.arrow hb).range_subset_iff (ha₂.arrow hb)).mpr
    (arrow_mono ((ha₁.range_subset_iff ha₂).mp h) le_rfl)

theorem IsClosure.comp_isClosure_iff {a b : Behavior} (ha : IsClosure a)
    (hb : IsClosure b) : IsClosure (Algebra.comp a b) ↔
      Algebra.comp a b = intersection a b := by
  constructor
  · intro h
    apply ext
    intro x
    apply le_antisymm
    · rw [Observation.Behavior.comp_apply]
      have hi := intersection_extensive a b x
      have ha' := intersection_left a b x
      have hb' := intersection_right a b x
      exact (app_mono le_rfl ((app_mono le_rfl hi).trans hb')).trans ha'
    · apply intersection_le (h.extensive x)
      · have he := h.idempotent x
        simp only [Observation.Behavior.comp_apply] at he ⊢
        exact (app_mono le_rfl (hb.extensive _)).trans_eq he
      · have he := h.idempotent x
        simp only [Observation.Behavior.comp_apply] at he ⊢
        exact (ha.extensive _).trans_eq he
  · intro h
    rw [h]
    exact closure_intersection a b

/-- An exact remaining obligation for mixed or recursive composition:
the outer cast must preserve fixed points of the inner cast. -/
theorem IsClosure.comp_isClosure_iff_preserves_fixed {a b : Behavior} (ha : IsClosure a)
    (hb : IsClosure b) : IsClosure (Algebra.comp a b) ↔
      ∀ x, app b x = x → app b (app a x) = app a x := by
  constructor
  · intro h x hx
    have hh := h.idempotent x
    simp only [Observation.Behavior.comp_apply, hx] at hh
    exact ((ha.extensive (app b (app a x))).trans_eq hh).antisymm (hb.extensive _)
  · intro h
    apply isClosure_of_extensive_idempotent
    · intro x
      rw [Observation.Behavior.comp_apply]
      exact (hb.extensive x).trans (ha.extensive _)
    · intro x
      simp only [Observation.Behavior.comp_apply]
      rw [h _ (hb.idempotent x), ha.idempotent]

end Hstar.TypeConstruction
