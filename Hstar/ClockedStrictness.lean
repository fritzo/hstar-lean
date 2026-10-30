module

public import Hstar.ClockedProjection

/-!
# Strict contexts expose their input at a smaller computational cost

Only strictness is used: every successful symbolic head must originate
from the input. Replacing its residual arguments by TOP can only shorten
the computation, by the cost demand relation.
-/

@[expose] public section

namespace Hstar.Observation

theorem strict_context_observe (t : HeadExpr (Fin 1))
    (hstrict : t.eval (fun _ => (⊥ : Behavior)) = ⊥)
    (hnvar : ∀ i, t ≠ .var i) {fuel : Nat} {x : Code} {xs : List Code}
    (hsource : Within fuel (t.instantiate (fun _ => x)) xs) :
    ∃ arity k, k < fuel ∧ Within k x (List.replicate arity .top) := by
  let m := xs.length
  obtain ⟨inputs, hinputs⟩ := ReadbackScope.exists_reverse_ofFn (k := m) xs rfl
  let codes : Fin (m + 1) → Code := Fin.snoc inputs x
  let lifted : HeadExpr (Fin (m + 1)) := t.rename (fun _ => Fin.last m)
  let probes : List (HeadExpr (Fin (m + 1))) := (etaPending m).map HeadExpr.var
  have ht : lifted.instantiate codes = t.instantiate (fun _ => x) := by
    simp only [lifted, HeadExpr.instantiate_rename, codes, Fin.snoc_last]
  have hp : probes.map (HeadExpr.instantiate codes) = xs := by
    simp only [probes, List.map_map, Function.comp_def, HeadExpr.instantiate]
    exact (Behavior.etaPending_values m inputs x).trans hinputs
  obtain ⟨result, cost, hr, hc, hcost, halt⟩ :=
    headExplore.captures_full codes fuel lifted probes (by rwa [ht, hp])
  let testEnv : Fin (m + 1) → Behavior := fun i => if i = Fin.last m then ⊥ else ⊤
  have henv : lifted.eval testEnv = ⊥ := by
    simpa only [lifted, HeadExpr.eval_rename, testEnv, ite_true] using hstrict
  have hbound : result.eval testEnv ≤ ⊥ := by
    have hh := (headExplore.sound fuel lifted probes result hr).sound testEnv
    simpa only [HeadExpr.evalStack, henv, Behavior.applyList_bot] using hh
  cases result with
  | top => exact False.elim (not_le_of_gt bot_lt_top hbound)
  | var v args =>
    have hv : v = Fin.last m := by
      by_contra hne
      have he : testEnv v = ⊤ := by simp only [testEnv, hne, ite_false]
      change Behavior.applyList (testEnv v) _ ≤ ⊥ at hbound
      rw [he, Behavior.applyList_top] at hbound
      exact not_le_of_gt bot_lt_top hbound
    subst v
    simp only [HeadResult.head, HeadResult.stack, codes, Fin.snoc_last, List.append_nil] at hc
    change Within cost x (args.map (HeadExpr.instantiate codes)) at hc
    obtain ⟨k, hk, hh⟩ := (CostDemand.refl cost x).observe
      (CostDemand.list_top (cost - 1) (args.map (HeadExpr.instantiate codes))) hc
    have hless : cost < fuel := by
      rcases halt with hlt | htop | ⟨i, hi⟩
      · exact hlt
      · cases htop
      · obtain ⟨j, hj⟩ := HeadExpr.rename_var_inv t (fun _ => Fin.last m) i hi
        exact False.elim (hnvar j hj)
    refine ⟨args.length, k, hk.trans_lt hless, ?_⟩
    simpa only [List.length_map] using hh

theorem strict_application_cost (r : Code)
    (hstrict : Behavior.app (Behavior.ofCode r) ⊥ = ⊥)
    {fuel : Nat} {x : Code} {args : List Code} (h : Within fuel (.app r x) args) :
    ∃ arity k, k < fuel ∧ Within k x (List.replicate arity .top) := by
  let t : HeadExpr (Fin 1) := .app (.const r) (.var 0)
  have hb : t.eval (fun _ => (⊥ : Behavior)) = ⊥ := hstrict
  apply strict_context_observe t hb ?_ h
  intro i hi
  change (HeadExpr.app (.const r) (.var 0) : HeadExpr (Fin 1)) = .var i at hi
  cases hi

theorem admissible_argument_cost (r sec : Code)
    (hadm : Algebra.Admissible (Behavior.ofCode r) (Behavior.ofCode sec))
    {fuel : Nat} {x : Code} {args : List Code} (h : Within fuel (.app r x) args) :
    ∃ arity k, k < fuel ∧ Within k x (List.replicate arity .top) :=
  strict_application_cost r (Behavior.admissible_strict hadm) h

end Hstar.Observation
