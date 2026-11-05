module

public import Hstar.CostDemand
public import Hstar.BohmNaryEta
public import Mathlib.Data.Fin.Tuple.Basic
import Hstar.BohmStrictness
import Hstar.BoundedHeadExact
import Hstar.HeadSpecialization
import Hstar.HeadSpineInversion
import Mathlib.Data.List.Forall2

/-!
# Cost of a uniformly decreasing unary context

Semantic identity-spine inversion restricts every exposed argument to the
corresponding original variable. A step-indexed cost relation transports
the residual computation through those arguments. A nonvariable context
spends a head step before exposing the original input.
-/

@[expose] public section

namespace Hstar.Observation

theorem uniform_args_cost (index : Nat)
    (hcost : ∀ (t : HeadExpr (Fin 1)), (∀ x : Behavior, t.eval (fun _ => x) ≤ x) →
      ∀ x : Code, CostDemand index (t.instantiate (fun _ => x)) x)
    {m : Nat} (args : List (HeadExpr (Fin m))) (xs : List (Fin m))
    (h : ∀ env : Fin m → Behavior,
      List.Forall₂ (· ≤ ·) (args.map (HeadExpr.eval env)) (xs.map env)) (codes : Fin m → Code) :
    List.Forall₂ (CostDemand index) (args.map (HeadExpr.instantiate codes)) (xs.map codes) := by
  induction args generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .nil
    | cons i xs => have hh := h (fun _ => ⊤); cases hh
  | cons a args ih =>
    cases xs with
    | nil => have hh := h (fun _ => ⊤); cases hh
    | cons i xs =>
      have ha : ∀ env : Fin m → Behavior, a.eval env ≤ env i := by
        intro env
        cases h env with | cons hh _ => exact hh
      apply List.Forall₂.cons
      · have hh := hcost (a.specialize codes i) (a.specialize_bound codes i ha) (codes i)
        rwa [HeadExpr.instantiate_specialize] at hh
      · apply ih xs
        intro env
        cases h env with | cons _ ht => exact ht

/-- A unary context below its input preserves success without increasing cost.
If the context is not a variable, the target computation is strictly shorter. -/
theorem unary_projection_observe (fuel : Nat) :
    ∀ (t : HeadExpr (Fin 1)), (∀ x : Behavior, t.eval (fun _ => x) ≤ x) →
      ∀ (x : Code) (xs ys : List Code),
        List.Forall₂ (CostDemand (fuel - 1)) xs ys →
        Within fuel (t.instantiate (fun _ => x)) xs →
          ∃ k, k ≤ fuel ∧ Within k x ys ∧ ((∀ i, t ≠ .var i) → k < fuel) := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro t hbelow x xs ys hargs hsource
    have ihCost (j : Nat) (hj : j < fuel) (u : HeadExpr (Fin 1))
        (hu : ∀ z : Behavior, u.eval (fun _ => z) ≤ z) (z : Code) :
        CostDemand j (u.instantiate (fun _ => z)) z := by
      apply CostDemand.of_observe
      intro l hl as bs hs hw
      obtain ⟨k, hk, hh, _⟩ := ih l (hl.trans_lt hj) u hu z as bs hs hw
      exact ⟨k, hk, hh⟩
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
    have hsem (env : Fin (m + 1) → Behavior) :
        result.eval env ≤ Behavior.applyList (env (Fin.last m)) ((etaPending m).map env) := by
      have hb : lifted.eval env ≤ env (Fin.last m) := by
        simpa only [lifted, HeadExpr.eval_rename] using hbelow (env (Fin.last m))
      have hh := (headExplore.sound fuel lifted probes result hr).sound env
      apply hh.trans
      simpa only [HeadExpr.evalStack, probes, List.map_map, Function.comp_def, HeadExpr.eval] using
        Behavior.applyList_mono hb ((etaPending m).map env)
    cases result with
    | top =>
      have hb := hsem (fun _ => ⊥)
      change ⊤ ≤ Behavior.applyList ⊥ _ at hb
      rw [Behavior.applyList_bot] at hb
      exact False.elim (not_le_of_gt bot_lt_top hb)
    | var v args =>
      have hinv := Behavior.head_spine_inversion m v args hsem
      obtain ⟨hv, hrel⟩ := hinv
      subst v
      simp only [HeadResult.head, HeadResult.stack, codes, Fin.snoc_last, List.append_nil] at hc
      change Within cost x (args.map (HeadExpr.instantiate codes)) at hc
      have hpos : 0 < cost := hc.cost_pos
      have hidx : cost - 1 < fuel := by omega
      have hargCost := uniform_args_cost (cost - 1) (ihCost (cost - 1) hidx) args (etaPending m) hrel codes
      have hpc : (etaPending m).map codes = xs :=
        (Behavior.etaPending_values m inputs x).trans hinputs
      rw [hpc] at hargCost
      have hargs' := hargs.imp (fun _ _ hh => hh.antitone (Nat.sub_le_sub_right hcost 1))
      obtain ⟨k, hk, hh⟩ := (CostDemand.refl cost x).observe (CostDemand.list_trans hargCost hargs') hc
      refine ⟨k, hk.trans hcost, hh, ?_⟩
      intro hnvar
      have hstrict : cost < fuel := by
        rcases halt with hlt | htop | ⟨i, hi⟩
        · exact hlt
        · cases htop
        · obtain ⟨j, hj⟩ := HeadExpr.rename_var_inv t (fun _ => Fin.last m) i hi
          exact False.elim (hnvar j hj)
      exact hk.trans_lt hstrict

theorem unary_projection_cost (fuel : Nat) (t : HeadExpr (Fin 1))
    (h : ∀ x : Behavior, t.eval (fun _ => x) ≤ x) (x : Code) :
    CostDemand fuel (t.instantiate (fun _ => x)) x := by
  apply CostDemand.of_observe
  intro m _ xs ys hs hw
  obtain ⟨k, hk, hh, _⟩ := unary_projection_observe m t h x xs ys hs hw
  exact ⟨k, hk, hh⟩

/-- The same cost transport for a symbolic machine state, with its stack explicit. -/
theorem canonical_spine_cost (fuel m : Nat) (t : HeadExpr (Fin (m + 1)))
    (stack : List (HeadExpr (Fin (m + 1))))
    (hbound : ∀ env : Fin (m + 1) → Behavior,
      t.evalStack env stack ≤ Behavior.applyList (env (Fin.last m)) ((etaPending m).map env))
    (inputs : Fin m → Code) (x : Code) (ys : List Code)
    (hargs : List.Forall₂ (CostDemand (fuel - 1)) (List.ofFn inputs).reverse ys)
    (hsource : Within fuel (t.instantiate (Fin.snoc inputs x))
      (stack.map (HeadExpr.instantiate (Fin.snoc inputs x)))) :
    ∃ k, k ≤ fuel ∧ Within k x ys ∧ ((∀ i, t ≠ .var i) → k < fuel) := by
  let codes : Fin (m + 1) → Code := Fin.snoc inputs x
  obtain ⟨result, cost, hr, hc, hcost, halt⟩ := headExplore.captures_full codes fuel t stack hsource
  have hsem (env : Fin (m + 1) → Behavior) :
      result.eval env ≤ Behavior.applyList (env (Fin.last m)) ((etaPending m).map env) :=
    ((headExplore.sound fuel t stack result hr).sound env).trans (hbound env)
  cases result with
  | top =>
    have hb := hsem (fun _ => ⊥)
    change ⊤ ≤ Behavior.applyList ⊥ _ at hb
    rw [Behavior.applyList_bot] at hb
    exact False.elim (not_le_of_gt bot_lt_top hb)
  | var v args =>
    obtain ⟨hv, hrel⟩ := Behavior.head_spine_inversion m v args hsem
    subst v
    simp only [HeadResult.head, HeadResult.stack, codes, Fin.snoc_last, List.append_nil] at hc
    change Within cost x (args.map (HeadExpr.instantiate codes)) at hc
    have hargCost := uniform_args_cost (cost - 1) (unary_projection_cost (cost - 1))
      args (etaPending m) hrel codes
    rw [show (etaPending m).map codes = (List.ofFn inputs).reverse from
      Behavior.etaPending_values m inputs x] at hargCost
    have hargs' := hargs.imp (fun _ _ hh => hh.antitone (Nat.sub_le_sub_right hcost 1))
    obtain ⟨k, hk, hh⟩ := (CostDemand.refl cost x).observe (CostDemand.list_trans hargCost hargs') hc
    refine ⟨k, hk.trans hcost, hh, ?_⟩
    intro hnvar
    have hstrict : cost < fuel := by
      rcases halt with hlt | htop | ⟨i, hi⟩
      · exact hlt
      · cases htop
      · exact False.elim (hnvar i hi)
    exact hk.trans_lt hstrict

/-- Machine-head cancellation spends a step even without an enclosing application node. -/
theorem admissible_cancel_head_cost (r sec : Code)
    (hadm : Algebra.Admissible (Behavior.ofCode r) (Behavior.ofCode sec))
    {fuel : Nat} {x : Code} {args : List Code} (h : Within fuel r (.app sec x :: args)) :
    ∃ k, k < fuel ∧ Within k x args := by
  let m := args.length
  obtain ⟨inputs, hinputs⟩ := ReadbackScope.exists_reverse_ofFn (k := m) args rfl
  let t : HeadExpr (Fin (m + 1)) := .const r
  let stack : List (HeadExpr (Fin (m + 1))) :=
    .app (.const sec) (.var (Fin.last m)) :: (etaPending m).map HeadExpr.var
  have hb (env : Fin (m + 1) → Behavior) :
      t.evalStack env stack ≤ Behavior.applyList (env (Fin.last m)) ((etaPending m).map env) := by
    have hh := (Algebra.admissible_iff _ _).mp hadm (env (Fin.last m))
    change Behavior.app (Behavior.ofCode r) (Behavior.app (Behavior.ofCode sec) (env (Fin.last m))) ≤
      env (Fin.last m) at hh
    simpa only [t, stack, HeadExpr.evalStack, HeadExpr.eval, List.map_cons, List.map_map,
      Function.comp_def, Behavior.applyList] using Behavior.applyList_mono hh ((etaPending m).map env)
  have hs : stack.map (HeadExpr.instantiate (Fin.snoc inputs x)) = .app sec x :: args := by
    simp only [stack, List.map_cons, List.map_map, Function.comp_def, HeadExpr.instantiate, Fin.snoc_last]
    rw [Behavior.etaPending_values, hinputs]
  obtain ⟨k, _, hk, hless⟩ := canonical_spine_cost fuel m t stack hb inputs x args
    (by rw [hinputs]; exact CostDemand.list_refl _ _) (by rwa [hs])
  refine ⟨k, hless ?_, hk⟩
  intro i hi
  change (HeadExpr.const r : HeadExpr (Fin (m + 1))) = .var i at hi
  cases hi

/-- Cancellation of an admissible retraction/section call strictly reduces
the length of every successful head computation, including pending arguments. -/
theorem admissible_cancel_cost (r sec : Code)
    (hadm : Algebra.Admissible (Behavior.ofCode r) (Behavior.ofCode sec))
    {fuel : Nat} {x : Code} {args : List Code} (h : Within fuel (.app r (.app sec x)) args) :
    ∃ k, k < fuel ∧ Within k x args := by
  let t : HeadExpr (Fin 1) := .app (.const r) (.app (.const sec) (.var 0))
  have hb : ∀ z : Behavior, t.eval (fun _ => z) ≤ z :=
    (Algebra.admissible_iff _ _).mp hadm
  obtain ⟨k, _, hk, hstrict⟩ := unary_projection_observe fuel t hb x args args
    (CostDemand.list_refl (fuel - 1) args) h
  refine ⟨k, hstrict ?_, hk⟩
  intro i hi
  change (HeadExpr.app (.const r) (.app (.const sec) (.var 0)) : HeadExpr (Fin 1)) = .var i at hi
  cases hi

end Hstar.Observation
