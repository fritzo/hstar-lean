module

public import Hstar.HeadReplay
public import Hstar.Solvability
public import Mathlib.Data.Fin.Tuple.Basic
import Hstar.BohmStrictness
import Hstar.BoundedHeadExact
import Hstar.CostDemand
import Hstar.HeadSpecialization
import Hstar.HeadSpineInversion
import Hstar.SemiCandidate

/-!
# Strict contexts expose their input at a smaller computational cost

Only strictness is used: every successful symbolic head must originate
from the input. Replacing its residual arguments by TOP can only shorten
the computation, by the cost demand relation.
-/

@[expose] public section

namespace Hstar.Observation

theorem strict_machine_observe (fuel m : Nat) (t : HeadExpr (Fin (m + 1)))
    (stack : List (HeadExpr (Fin (m + 1))))
    (hkill : ∀ env : Fin (m + 1) → Behavior, env (Fin.last m) = ⊥ → t.evalStack env stack = ⊥)
    (inputs : Fin m → Code) (x : Code)
    (hsource : Within fuel (t.instantiate (Fin.snoc inputs x))
      (stack.map (HeadExpr.instantiate (Fin.snoc inputs x)))) :
    ∃ arity k, k ≤ fuel ∧ Within k x (List.replicate arity .top) ∧
      ((∀ i, t ≠ .var i) → k < fuel) := by
  let codes : Fin (m + 1) → Code := Fin.snoc inputs x
  obtain ⟨result, cost, hr, hc, hcost, halt⟩ := headExplore.captures_full codes fuel t stack hsource
  let testEnv : Fin (m + 1) → Behavior := fun i => if i = Fin.last m then ⊥ else ⊤
  have hbound : result.eval testEnv ≤ ⊥ := by
    have hh := (headExplore.sound fuel t stack result hr).sound testEnv
    exact hh.trans_eq (hkill testEnv (by simp only [testEnv, ite_true]))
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
    refine ⟨args.length, k, hk.trans hcost, ?_, ?_⟩
    · simpa only [List.length_map] using hh
    · intro hnvar
      have hless : cost < fuel := by
        rcases halt with hlt | htop | ⟨i, hi⟩
        · exact hlt
        · cases htop
        · exact False.elim (hnvar i hi)
      exact hk.trans_lt hless

theorem strict_head_argument_cost (r : Code)
    (hstrict : Behavior.app (Behavior.ofCode r) ⊥ = ⊥)
    {fuel : Nat} {x : Code} {args : List Code} (h : Within fuel r (x :: args)) :
    ∃ arity k, k < fuel ∧ Within k x (List.replicate arity .top) := by
  let m := args.length
  obtain ⟨inputs, hinputs⟩ := ReadbackScope.exists_reverse_ofFn (k := m) args rfl
  let t : HeadExpr (Fin (m + 1)) := .const r
  let stack : List (HeadExpr (Fin (m + 1))) :=
    .var (Fin.last m) :: (etaPending m).map HeadExpr.var
  have hkill (env : Fin (m + 1) → Behavior) (he : env (Fin.last m) = ⊥) :
      t.evalStack env stack = ⊥ := by
    simp only [t, stack, HeadExpr.evalStack, HeadExpr.eval, List.map_cons, Behavior.applyList]
    rw [he, hstrict, Behavior.applyList_bot]
  have hs : stack.map (HeadExpr.instantiate (Fin.snoc inputs x)) = x :: args := by
    simp only [stack, List.map_cons, List.map_map, Function.comp_def, HeadExpr.instantiate, Fin.snoc_last]
    rw [Behavior.etaPending_values, hinputs]
  obtain ⟨arity, k, _, hk, hless⟩ := strict_machine_observe fuel m t stack hkill inputs x (by rwa [hs])
  refine ⟨arity, k, hless ?_, hk⟩
  intro i hi
  change (HeadExpr.const r : HeadExpr (Fin (m + 1))) = .var i at hi
  cases hi

theorem admissible_head_argument_cost (r sec : Code)
    (hadm : Algebra.Admissible (Behavior.ofCode r) (Behavior.ofCode sec))
    {fuel : Nat} {x : Code} {args : List Code} (h : Within fuel r (x :: args)) :
    ∃ arity k, k < fuel ∧ Within k x (List.replicate arity .top) :=
  strict_head_argument_cost r (Behavior.admissible_strict hadm) h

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
