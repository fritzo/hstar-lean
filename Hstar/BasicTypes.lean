module

public import Hstar.Unit
public import Hstar.Bool
public import Hstar.Box
public import Hstar.Prod
public import Hstar.Maybe
public import Hstar.Sum
public import Hstar.Nuum
public import Hstar.Num

/-!
# Basic type rule interface

Import this module for the concrete basic type results. The focused type
modules supply the substantive range/reconstruction proofs. This module
connects the earlier independent DIV/SEMI constructions to their exact A
expressions, records their comparison rules, and checks TOP/I/V as types.
-/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Term

/-- λr s f. r ∘ f ∘ s, the exact SEMI callback in types.theory. -/
def semiTransport : Term := Expr.closeFin
  ((.app (.app (.const .b) (.var 2)) (.app (.app (.const .b) (.var 0)) (.var 1)) :
    Expr (Fin 3)).bindFin.bindFin.bindFin)

def rawSemi : Term := .app .aConstructor .semiTransport

end Hstar.Term

namespace Hstar.Observation.Behavior

/-- The operational Y agrees with `COMP (W I) (CB (W I))` in sk.theory. -/
theorem leastFixedPoint_eq_pomagma_y :
    (Algebra.denote .leastFixedPoint : Behavior) = Algebra.comp (Algebra.denote .selfApply)
      (app (Algebra.denote .cb) (Algebra.denote .selfApply)) := by
  apply ext
  intro f
  rw [leastFixedPoint_apply, comp_apply]
  have hc : app (app (Algebra.denote .cb) (Algebra.denote .selfApply)) f =
      app (app (Algebra.denote .b) f) (Algebra.denote .selfApply) := by
    apply ext
    intro x
    change Algebra.app (Algebra.app (Algebra.app (Algebra.denote .cb) _) _) x =
      Algebra.app (Algebra.app (Algebra.app (Algebra.denote .b) _) _) x
    rw [Algebra.cb_apply, Algebra.b_apply]
  rw [hc]
  simp only [fixed, primitive_b_eq, selfApply_eq]

/-- A reusable wrapper-removal criterion for concrete closures. -/
theorem closure_eq_of_extensive_idempotent (c : Behavior)
    (hext : ∀ x, x ≤ app c x) (hidem : ∀ x, app c (app c x) = app c x) : closure c = c := by
  apply ext
  intro x
  exact (closure_le _ (hext x) (hidem x).le).antisymm
    ((app_mono le_rfl (le_closure c x)).trans (map_closure_le _ _))

theorem behavior_le_closure (a : Behavior) : a ≤ closure a := by
  apply Algebra.le_of_app_le
  intro x
  change app a x ≤ app (closure a) x
  exact (app_mono le_rfl (le_closure a x)).trans (map_closure_le a x)

theorem closure_closure (a : Behavior) : closure (closure a) = closure a :=
  closure_eq_of_extensive_idempotent _ (le_closure a) (closure_idempotent a)

theorem closure_top : closure (⊤ : Behavior) = ⊤ := by
  apply ext
  intro x
  rw [top_apply]
  have h := map_closure_le (⊤ : Behavior) x
  rw [top_apply] at h
  exact _root_.le_top.antisymm h

theorem closure_identity : closure (Algebra.denote .identity) = Algebra.denote .identity := by
  apply closure_eq_of_extensive_idempotent
  · intro x
    exact (identity_apply x).symm.le
  · intro x
    rw [identity_apply, identity_apply]

theorem closure_universe : closure (Algebra.denote .closure) = Algebra.denote .closure := by
  apply closure_eq_of_extensive_idempotent
  · intro a
    exact behavior_le_closure a
  · intro a
    exact closure_closure a

theorem closure_div : closure div = div :=
  closure_eq_of_extensive_idempotent _ le_div div_idempotent

theorem closure_semiCandidate : closure semiCandidate = semiCandidate :=
  closure_eq_of_extensive_idempotent _ semiCandidate_extensive semiCandidate_idempotent

/-- The exact raw A expression for DIV agrees with the independent V K term. -/
theorem aConstructor_k : app aConstructor (Algebra.denote .k) = div := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff (Algebra.denote .k) [] div).mpr
    intro r s hadm
    change app (app (Algebra.denote .k) r) s ≤ div
    rw [k_apply]
    exact (le_div_iff_strict r).mpr (admissible_strict hadm)
  · have h := (aConstructor_head_le_iff (Algebra.denote .k) []
      (app aConstructor (Algebra.denote .k))).mp le_rfl div ⊥ strictness_generated.admissible
    simpa only [applyList, k_apply] using h

def rawSemi : Behavior := Algebra.denote .rawSemi

theorem semiTransport_apply (r s f : Behavior) :
    app (app (app (Algebra.denote .semiTransport) r) s) f = Algebra.comp r (Algebra.comp f s) := by
  simp only [Term.semiTransport, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval, Fin.cases_zero]
  rfl

theorem rawSemi_le_iff (f z : Behavior) : app rawSemi f ≤ z ↔
    ∀ r s, Algebra.Admissible r s → Algebra.comp r (Algebra.comp f s) ≤ z := by
  change app (app aConstructor (Algebra.denote .semiTransport)) f ≤ z ↔ _
  have h := aConstructor_head_le_iff (Algebra.denote .semiTransport) [f] z
  simpa only [applyList, semiTransport_apply] using h

theorem rawSemi_eq_semiCandidate : rawSemi = semiCandidate := by
  apply ext
  intro f
  apply le_antisymm
  · apply (rawSemi_le_iff f _).mpr
    intro r s hadm
    simpa only [semiStep_eq_semiCandidate] using admissible_conjugation_le_semiStep hadm f
  · rw [← semiStep_eq_semiCandidate]
    apply (semiStep_le_iff f _).mpr
    intro p hp
    exact (rawSemi_le_iff f _).mp le_rfl p.1 p.2 hp.admissible

theorem div_range_rule (x : Behavior) : app div x = ⊤ ∨ x = ⊥ := by
  rcases div_range x with h | h
  · exact Or.inr (_root_.bot_le.antisymm' (h ▸ le_div x))
  · exact Or.inl h

theorem semiCandidate_range_rule (x : Behavior) :
    app semiCandidate x = ⊤ ∨ app semiCandidate x = Algebra.denote .identity ∨ x = ⊥ := by
  rcases semiCandidate_range x with h | h | h
  · exact Or.inr (Or.inr (_root_.bot_le.antisymm' (h ▸ semiCandidate_extensive x)))
  · exact Or.inr (Or.inl h)
  · exact Or.inl h

theorem rawBoool_range_rule (x : Behavior) :
    app rawBoool x = ⊤ ∨ app rawBoool x = Algebra.denote .j ∨ app rawBoool x = Algebra.denote .k ∨
      app rawBoool x = falseSelector ∨ x = ⊥ := by
  rcases rawBoool_range x with h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (_root_.bot_le.antisymm' (h ▸ rawBoool_extensive x)))))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inl h)
  · exact Or.inl h

theorem div_comp_le_iff (f g : Behavior) :
    Algebra.comp f div ≤ Algebra.comp g div ↔ app f ⊤ ≤ app g ⊤ ∧ app f ⊥ ≤ app g ⊥ := by
  rw [comp_le_iff_of_idempotent div f g div_idempotent]
  constructor
  · intro h
    exact ⟨h ⊤ div_top, h ⊥ div_bot⟩
  · rintro ⟨ht, hb⟩ x hx
    rcases (div_fixed_iff x).mp hx with rfl | rfl
    · exact hb
    · exact ht

theorem semiCandidate_comp_le_iff (f g : Behavior) :
    Algebra.comp f semiCandidate ≤ Algebra.comp g semiCandidate ↔
      app f ⊤ ≤ app g ⊤ ∧ app f (Algebra.denote .identity) ≤ app g (Algebra.denote .identity) ∧
      app f ⊥ ≤ app g ⊥ := by
  rw [comp_le_iff_of_idempotent semiCandidate f g semiCandidate_idempotent]
  constructor
  · intro h
    exact ⟨h ⊤ semiCandidate_top, h _ semiCandidate_identity, h ⊥ semiCandidate_bot⟩
  · rintro ⟨ht, hi, hb⟩ x hx
    rcases (semiCandidate_fixed_iff x).mp hx with rfl | rfl | rfl
    · exact hb
    · exact hi
    · exact ht

theorem rawBoool_comp_le_iff (f g : Behavior) :
    Algebra.comp f rawBoool ≤ Algebra.comp g rawBoool ↔
      app f ⊤ ≤ app g ⊤ ∧ app f (Algebra.denote .j) ≤ app g (Algebra.denote .j) ∧
      app f (Algebra.denote .k) ≤ app g (Algebra.denote .k) ∧
      app f falseSelector ≤ app g falseSelector ∧ app f ⊥ ≤ app g ⊥ := by
  rw [comp_le_iff_of_idempotent rawBoool f g rawBoool_idempotent]
  constructor
  · intro h
    exact ⟨h ⊤ rawBoool_top, h _ rawBoool_join, h _ rawBoool_k, h _ rawBoool_false, h ⊥ rawBoool_bot⟩
  · rintro ⟨ht, hj, hk, hf, hb⟩ x hx
    rcases (rawBoool_fixed_iff x).mp hx with rfl | rfl | rfl | rfl | rfl
    · exact hb
    · exact hk
    · exact hf
    · exact hj
    · exact ht

end Hstar.Observation.Behavior
