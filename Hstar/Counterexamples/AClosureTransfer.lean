module

public import Hstar.A.Reduction
public import Hstar.TypeClosure
import Hstar.AdjointPairs

/-! # A join of closure instances can fail idempotence -/

@[expose] public section

namespace Hstar.Term

/-- λr s. V (λy. let z = ⟨r,s⟩ | y K in ⟨z,z⟩). -/
def duplicateClosure : Term := Expr.closeFin
  ((.app (.const .closure)
    (let p : Expr (Fin 3) := .app (.app (.const .pair) (.var 2)) (.var 1)
     let z := Expr.app (.app (.const .j) p) (.app (.var 0) (.const .k))
     (.app (.app (.const .pair) z) z : Expr (Fin 3)).bindFin) :
    Expr (Fin 2)).bindFin.bindFin)

end Hstar.Term

namespace Hstar.Observation.Behavior

open TypeConstruction

private theorem instance_eq (r s : Behavior) :
    ∃ a, app (app (Algebra.denote .duplicateClosure) r) s = closure a ∧
      ∀ y, app a y = Algebra.pair (Algebra.pair r s ⊔ app y (Algebra.denote .k))
        (Algebra.pair r s ⊔ app y (Algebra.denote .k)) := by
  simp only [Term.duplicateClosure, Expr.denote_closeFin, Expr.eval_bindFin_apply,
    Algebra.eval]
  refine ⟨_, rfl, fun y => ?_⟩
  simp only [Expr.eval_bindFin_apply, Algebra.eval, Fin.cases_zero]
  rfl

theorem duplicateClosure_instance (r s : Behavior) :
    IsClosure (app (app (Algebra.denote .duplicateClosure) r) s) := by
  obtain ⟨a, ha, _⟩ := instance_eq r s
  rw [ha]
  exact isClosure_closure a

private theorem step (r s x : Behavior) :
    Algebra.pair (Algebra.pair r s ⊔ app x (Algebra.denote .k))
      (Algebra.pair r s ⊔ app x (Algebra.denote .k)) ≤
      app (app (app (Algebra.denote .duplicateClosure) r) s) x := by
  obtain ⟨a, ha, he⟩ := instance_eq r s
  rw [ha, ← he x]
  exact (app_mono le_rfl (le_closure a x)).trans (map_closure_le a x)

theorem duplicateClosure_bot :
    app (app aConstructor (Algebra.denote .duplicateClosure)) ⊥ =
      app aConstructor (Algebra.denote .duplicateBoundPair) := by
  apply le_antisymm
  · apply (aConstructor_head_le_iff _ [⊥] _).mpr
    intro r s h
    refine le_trans ?_ (aBind_instance_le (Algebra.denote .duplicateBoundPair) [] h)
    obtain ⟨a, ha, he⟩ := instance_eq r s
    simp only [applyList, ha, duplicateBoundPair_apply]
    apply closure_le a _root_.bot_le
    rw [he, pair_apply, k_apply, sup_idem]
  · apply (aConstructor_head_le_iff _ [] _).mpr
    intro r s h
    refine le_trans ?_ (aBind_instance_le (Algebra.denote .duplicateClosure) [⊥] h)
    simp only [applyList, duplicateBoundPair_apply]
    exact (pair_mono le_sup_left le_sup_left).trans (step r s ⊥)

theorem not_isClosure_aBind_duplicateClosure :
    ¬ IsClosure (app aConstructor (Algebra.denote .duplicateClosure)) := by
  intro hc
  let d := app aConstructor (Algebra.denote .duplicateBoundPair)
  have hd : aConstructor ≤ app d (Algebra.denote .k) := by
    apply (traces_le_iff _ _).mp
    intro args ht
    obtain ⟨r, s, h, hp⟩ := (aConstructor_trace_iff args).mp ht
    have he := app_mono (aBind_instance_le (Algebra.denote .duplicateBoundPair) [] h)
      (le_refl (Algebra.denote .k))
    simp only [applyList, duplicateBoundPair_apply, pair_apply, k_apply] at he
    exact (traces_le_iff _ _).mpr he hp
  have hi := hc.idempotent ⊥
  rw [duplicateClosure_bot] at hi
  apply (not_le_of_gt aBind_duplicate_strict)
  have h := strictness_generated.admissible
  exact (pair_mono (hd.trans le_sup_right) (hd.trans le_sup_right)).trans
    ((step div ⊥ d).trans ((aBind_instance_le (Algebra.denote .duplicateClosure) [d] h).trans_eq hi))

end Hstar.Observation.Behavior
