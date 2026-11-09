module

public import Hstar.TypeIntersection
public import Hstar.AlgebraicCasts
public import Hstar.SemiJoin
import Hstar.AlgebraicTypes

/-! # The raw recursive numeral closure NUUM -/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Term

def nuumStep : Term := Expr.closeFin
  ((.app (.app (.const .intersection) (.const .rawMaaybe))
    (.app (.app (.const .pair) (.const .k))
      (.app (.app (.const .b) (.const .inr)) (.var 0))) : Expr (Fin 1)).bindFin)

def nuumCast : Term := .app .leastFixedPoint .nuumStep

def nuumInfinity : Term := .app .leastFixedPoint .inr

end Hstar.Term

namespace Hstar.Observation.Behavior

def nuumCast : Behavior := Algebra.denote .nuumCast

def nuumInfinity : Behavior := Algebra.denote .nuumInfinity

theorem nuumStep_apply (t : Behavior) :
    app (Algebra.denote .nuumStep) t =
      intersection rawMaaybe (Algebra.pair (Algebra.denote .k) (Algebra.comp (Algebra.denote .inr) t)) := by
  simp only [Term.nuumStep, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval, Fin.cases_zero]
  change app (app (Algebra.denote .intersection) rawMaaybe)
    (Algebra.pair (Algebra.denote .k) (Algebra.comp (Algebra.denote .inr) t)) = _
  exact intersection_apply _ _

theorem nuumCast_eq_fixed : nuumCast = fixed (Algebra.denote .nuumStep) :=
  leastFixedPoint_apply _

theorem nuumCast_unfold : nuumCast =
    intersection rawMaaybe (Algebra.pair (Algebra.denote .k) (Algebra.comp (Algebra.denote .inr) nuumCast)) := by
  calc
    nuumCast = app (Algebra.denote .nuumStep) nuumCast := by
      rw [nuumCast_eq_fixed]
      exact fixed_unfold _
    _ = _ := nuumStep_apply _

theorem nuumCast_extensive (x : Behavior) : x ≤ app nuumCast x := by
  rw [nuumCast_unfold]
  exact intersection_extensive _ _ _

theorem nuumCast_idempotent (x : Behavior) : app nuumCast (app nuumCast x) = app nuumCast x := by
  rw [nuumCast_unfold]
  exact intersection_idempotent _ _ _

theorem closure_nuumCast : closure nuumCast = nuumCast := by
  conv_lhs => rw [nuumCast_unfold]
  rw [closure_intersection]
  exact nuumCast_unfold.symm

theorem nuumCast_bot : app nuumCast ⊥ = ⊥ := by
  rw [nuumCast_unfold, intersection_fixed_iff]
  refine ⟨MaaybeNatural.bot.fixed.le, ?_⟩
  rw [pair_apply, bot_apply, bot_apply]

theorem nuumCast_k : app nuumCast (Algebra.denote .k) = Algebra.denote .k := by
  rw [nuumCast_unfold, intersection_fixed_iff]
  refine ⟨MaaybeNatural.none.fixed.le, ?_⟩
  rw [pair_apply, k_apply]

theorem nuumCast_inr (x : Behavior) : app nuumCast (inr (app nuumCast x)) = inr (app nuumCast x) := by
  have h := (intersection_fixed_iff rawMaaybe
    (Algebra.pair (Algebra.denote .k) (Algebra.comp (Algebra.denote .inr) nuumCast))
    (inr (app nuumCast x))).mpr
    ⟨(MaaybeNatural.some _).fixed.le, by
      rw [pair_apply, inr_apply, comp_apply, nuumCast_idempotent]; exact le_rfl⟩
  rwa [← nuumCast_unfold] at h

/-- NUUM recursively casts every successor payload, including noninhabitants. -/
theorem nuumCast_inr_eq (x : Behavior) :
    app nuumCast (inr x) = inr (app nuumCast x) := by
  apply le_antisymm
  · exact (app_mono le_rfl (app_mono le_rfl (nuumCast_extensive x))).trans_eq
      (nuumCast_inr x)
  · have h := intersection_right rawMaaybe
      (Algebra.pair (Algebra.denote .k) (Algebra.comp (Algebra.denote .inr) nuumCast)) (inr x)
    rw [← nuumCast_unfold] at h
    have hh := (app_mono (le_refl
      (Algebra.pair (Algebra.denote .k) (Algebra.comp (Algebra.denote .inr) nuumCast)))
      (nuumCast_extensive (inr x))).trans h
    rwa [pair_apply, inr_apply, comp_apply] at hh

theorem nuumCast_preservesJoin : PreservesJoin nuumCast := by
  rw [nuumCast_unfold]
  apply closure_preservesJoin (a := rawMaaybe ⊔
    Algebra.pair (Algebra.denote .k) (Algebra.comp (Algebra.denote .inr) nuumCast))
  intro x y
  rw [sup_app, sup_app, sup_app, rawMaaybe_preservesJoin x y]
  simp only [pair_apply, sup_app]
  exact sup_sup_sup_comm _ _ _ _

theorem nuumInfinity_eq_fixed : nuumInfinity = fixed (Algebra.denote .inr) := by
  change app (Algebra.denote .leastFixedPoint) (Algebra.denote .inr) = _
  exact leastFixedPoint_apply _

theorem nuumInfinity_unfold : nuumInfinity = inr nuumInfinity := by
  rw [nuumInfinity_eq_fixed]
  exact fixed_unfold _

theorem nuumCast_infinity : app nuumCast nuumInfinity = nuumInfinity := by
  apply le_antisymm ?_ (nuumCast_extensive _)
  rw [nuumCast_eq_fixed]
  apply (fixed_app_le_iff_unfold _ _ _).mpr
  intro n
  induction n with
  | zero =>
    change app (⊥ : Behavior) nuumInfinity ≤ nuumInfinity
    rw [bot_apply]
    exact _root_.bot_le
  | succ n ih =>
    change app (app (Algebra.denote .nuumStep) (unfold (Algebra.denote .nuumStep) n)) _ ≤ _
    rw [nuumStep_apply]
    apply intersection_le le_rfl
    · apply le_of_eq
      calc
        app rawMaaybe nuumInfinity = app rawMaaybe (inr nuumInfinity) :=
          congrArg (app rawMaaybe) nuumInfinity_unfold
        _ = inr nuumInfinity := (MaaybeNatural.some _).fixed
        _ = nuumInfinity := nuumInfinity_unfold.symm
    · rw [pair_apply, nuumInfinity_unfold, inr_apply, comp_apply]
      exact app_mono le_rfl ih

end Hstar.Observation.Behavior
