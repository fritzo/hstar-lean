module

public import Hstar.Boool
public import Hstar.TypeIntersection

/-!
# Disambiguated Boolean closure

The exact Pomagma disambiguator fixes BOT, K, F and TOP, and raises J to
TOP. The existing five-value BOOOL classification therefore suffices for
BOOL's whole range; no additional parametricity assumption is used.
-/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Term

def boolDisambiguator : Term := Expr.closeFin
  ((.app (.app (.var 0) (.app (.app (.var 0) (.const .k)) (.const .top)))
    (.app (.app (.var 0) (.const .top)) (.const (.app .k .identity))) : Expr (Fin 1)).bindFin)

def boolCast : Term := .app (.app .intersection .rawBoool) .boolDisambiguator

end Hstar.Term

namespace Hstar.Observation.Behavior

def boolDisambiguator : Behavior := Algebra.denote .boolDisambiguator

def boolCast : Behavior := Algebra.denote .boolCast

theorem boolDisambiguator_apply (x : Behavior) :
    app boolDisambiguator x =
      app (app x (app (app x (Algebra.denote .k)) ⊤)) (app (app x ⊤) falseSelector) := by
  simp only [boolDisambiguator, Term.boolDisambiguator, Expr.denote_closeFin,
    Expr.eval_bindFin_apply, Algebra.eval, Fin.cases_zero, denote_top]
  rfl

theorem boolCast_eq_intersection : boolCast = intersection rawBoool boolDisambiguator :=
  intersection_apply _ _

theorem boolDisambiguator_bot : app boolDisambiguator ⊥ = ⊥ := by
  rw [boolDisambiguator_apply, bot_apply, bot_apply]

theorem boolDisambiguator_k : app boolDisambiguator (Algebra.denote .k) = Algebra.denote .k := by
  rw [boolDisambiguator_apply, k_apply, k_apply]

theorem boolDisambiguator_false : app boolDisambiguator falseSelector = falseSelector := by
  rw [boolDisambiguator_apply, falseSelector_apply, falseSelector_apply]

theorem boolDisambiguator_join : app boolDisambiguator (Algebra.denote .j) = ⊤ := by
  rw [boolDisambiguator_apply, j_apply, j_apply, j_apply, sup_top_eq, top_sup_eq]

theorem boolDisambiguator_top : app boolDisambiguator ⊤ = ⊤ := by
  rw [boolDisambiguator_apply, top_apply, top_apply]

theorem boolCast_extensive (x : Behavior) : x ≤ app boolCast x := by
  rw [boolCast_eq_intersection]
  exact intersection_extensive _ _ _

theorem boolCast_idempotent (x : Behavior) : app boolCast (app boolCast x) = app boolCast x := by
  rw [boolCast_eq_intersection]
  exact intersection_idempotent _ _ _

theorem boolCast_fixed_iff (x : Behavior) :
    app boolCast x = x ↔
      x = ⊥ ∨ x = Algebra.denote .k ∨ x = falseSelector ∨ x = ⊤ := by
  rw [boolCast_eq_intersection, intersection_fixed_iff]
  constructor
  · rintro ⟨ha, hd⟩
    have hx := (rawBoool_fixed_iff x).mp (ha.antisymm (rawBoool_extensive x))
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rw [boolDisambiguator_join] at hd
      have hb := app_mono (app_mono hd (le_refl (⊥ : Behavior))) (le_refl (⊥ : Behavior))
      rw [top_apply, top_apply, j_apply, sup_idem] at hb
      exact False.elim (not_le_of_gt bot_lt_top hb)
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨rawBoool_bot.le, boolDisambiguator_bot.le⟩
    · exact ⟨rawBoool_k.le, boolDisambiguator_k.le⟩
    · exact ⟨rawBoool_false.le, boolDisambiguator_false.le⟩
    · exact ⟨rawBoool_top.le, boolDisambiguator_top.le⟩

theorem boolCast_bot : app boolCast ⊥ = ⊥ :=
  (boolCast_fixed_iff _).mpr (Or.inl rfl)

theorem boolCast_k : app boolCast (Algebra.denote .k) = Algebra.denote .k :=
  (boolCast_fixed_iff _).mpr (Or.inr (Or.inl rfl))

theorem boolCast_false : app boolCast falseSelector = falseSelector :=
  (boolCast_fixed_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))

theorem boolCast_top : app boolCast ⊤ = ⊤ :=
  (boolCast_fixed_iff _).mpr (Or.inr (Or.inr (Or.inr rfl)))

theorem boolCast_range (x : Behavior) :
    app boolCast x = ⊤ ∨ app boolCast x = Algebra.denote .k ∨
      app boolCast x = falseSelector ∨ x = ⊥ := by
  rcases (boolCast_fixed_iff _).mp (boolCast_idempotent x) with h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (_root_.bot_le.antisymm' (h ▸ boolCast_extensive x))))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inl h

theorem closure_boolCast : closure boolCast = boolCast := by
  rw [boolCast_eq_intersection]
  exact closure_intersection _ _

theorem boolCast_join : app boolCast (Algebra.denote .j) = ⊤ := by
  have hl := intersection_right rawBoool boolDisambiguator (Algebra.denote .j)
  have hu := app_mono (le_refl boolDisambiguator) (boolCast_extensive (Algebra.denote .j))
  rw [boolDisambiguator_join] at hu
  rw [← boolCast_eq_intersection] at hl
  exact _root_.le_top.antisymm (hu.trans hl)

theorem boolCast_comp_le_iff (f g : Behavior) :
    Algebra.comp f boolCast ≤ Algebra.comp g boolCast ↔
      app f ⊤ ≤ app g ⊤ ∧
      app f (Algebra.denote .k) ≤ app g (Algebra.denote .k) ∧
      app f falseSelector ≤ app g falseSelector ∧ app f ⊥ ≤ app g ⊥ := by
  rw [comp_le_iff_of_idempotent boolCast f g boolCast_idempotent]
  constructor
  · intro h
    exact ⟨h ⊤ boolCast_top, h _ boolCast_k, h _ boolCast_false, h ⊥ boolCast_bot⟩
  · rintro ⟨ht, hk, hf, hb⟩ x hx
    rcases (boolCast_fixed_iff x).mp hx with rfl | rfl | rfl | rfl
    · exact hb
    · exact hk
    · exact hf
    · exact ht

end Hstar.Observation.Behavior
