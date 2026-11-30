module

public import Hstar.BasicTypes
public import Hstar.Bool
public import Hstar.TypeClosure
import Hstar.A.Leastness
import Hstar.Semi.Repair
import Hstar.StrictPairCompleteness
import Hstar.A.Reduction
import Hstar.Semi

/-! Checked computations used in the exposition of definable data types. -/

@[expose] public section

namespace Hstar.Term

def booleanNegation : Term :=
  Expr.closeFin ((.app (.app (.var 0) (.const (.app .k .identity))) (.const .k) :
    Expr (Fin 1)).bindFin)

end Hstar.Term

namespace Hstar.Observation.Behavior

theorem rawSemi_cases (f : Behavior) [Decidable (f = ⊥)]
    [Decidable (f ≤ Algebra.denote .identity)] :
    app rawSemi f =
      if f = ⊥ then ⊥ else if f ≤ Algebra.denote .identity then Algebra.denote .identity else ⊤ := by
  rw [rawSemi_eq_semiCandidate]
  split
  · rename_i h
    subst f
    exact semiCandidate_bot
  · rename_i hb
    split
    · exact semiCandidate_eq_identity_of_le hb ‹f ≤ Algebra.denote .identity›
    · exact semiCandidate_raise ‹¬ f ≤ Algebra.denote .identity›

theorem div_rejects_nonstrict (f : Behavior) (h : app f ⊥ ≠ ⊥) :
    Algebra.Admissible div ⊥ ∧ Algebra.comp div (Algebra.comp f ⊥) = ⊤ := by
  refine ⟨(admissible_div_iff_bot _).mpr rfl, ?_⟩
  apply ext
  intro x
  rw [comp_apply, comp_apply, bot_apply, div_eq_top_of_ne_bot h, top_apply]

/-- Binding the composition of an admissible pair gives identity. -/
theorem aBind_comp : app aConstructor (Algebra.denote .b) = Algebra.denote .identity := by
  simpa only [identity_apply] using
    aBind_fusion (Algebra.denote .b) (Algebra.denote .identity) (fun r s => by
      rw [identity_apply]
      rfl)

theorem aBind_sup (m n p : Behavior)
    (hp : ∀ r s, app (app p r) s = app (app m r) s ⊔ app (app n r) s) :
    app aConstructor p = app aConstructor m ⊔ app aConstructor n := by
  have h : p = m ⊔ n := by
    apply ext
    intro r
    apply ext
    intro s
    rw [sup_app, sup_app, hp]
  rw [h, aConstructor_app_sup]

def booleanNegation (cast : Behavior) : Behavior :=
  app (TypeConstruction.arrow cast cast) (Algebra.denote .booleanNegation)

theorem booleanNegation_apply (cast x : Behavior) :
    app (booleanNegation cast) x = app cast
      (app (app (app cast x) falseSelector) (Algebra.denote .k)) := by
  rw [booleanNegation, TypeConstruction.arrow_apply]
  simp only [Term.booleanNegation, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  rfl

theorem boolNegation_k : app (booleanNegation boolCast) (Algebra.denote .k) = falseSelector := by
  rw [booleanNegation_apply, boolCast_k, k_apply, boolCast_false]

theorem boolNegation_false : app (booleanNegation boolCast) falseSelector = Algebra.denote .k := by
  rw [booleanNegation_apply, boolCast_false, falseSelector_apply, boolCast_k]

theorem boolNegation_join : app (booleanNegation boolCast) (Algebra.denote .j) = ⊤ := by
  rw [booleanNegation_apply, boolCast_join, top_apply, top_apply, boolCast_top]

theorem boolNegation_comp :
    Algebra.comp (booleanNegation boolCast) (booleanNegation boolCast) = boolCast := by
  apply ext
  intro x
  rw [comp_apply]
  rcases boolCast_range x with hx | hx | hx | hx
  · rw [booleanNegation_apply boolCast x, hx, top_apply, top_apply, boolCast_top,
      booleanNegation_apply, boolCast_top, top_apply, top_apply, boolCast_top]
  · rw [booleanNegation_apply boolCast x, hx, k_apply, boolCast_false, boolNegation_false]
  · rw [booleanNegation_apply boolCast x, hx, falseSelector_apply, boolCast_k, boolNegation_k]
  · have hb : app (booleanNegation boolCast) ⊥ = ⊥ := by
      rw [booleanNegation_apply, boolCast_bot, bot_apply, bot_apply, boolCast_bot]
    rw [hx, hb, hb, boolCast_bot]

theorem booolNegation_join : app (booleanNegation rawBoool) (Algebra.denote .j) = Algebra.denote .j := by
  rw [booleanNegation_apply, rawBoool_join, Observation.Behavior.j_apply, sup_comm, k_sup_false, rawBoool_join]

end Hstar.Observation.Behavior
