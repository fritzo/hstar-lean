module

public import Hstar.ExactCallbacks
public import Hstar.HeadReadback
import Hstar.BohmStrictness
import Hstar.ExactDensity

/-! Correlated pair observations as symbolic machine states. -/

@[expose] public section

namespace Hstar.Observation

def pairCodeEnv (r sec : Code) : Fin 2 → Code := Fin.cases sec (Fin.cases r Fin.elim0)

theorem pairCodeEnv_zero (r sec : Code) : pairCodeEnv r sec 0 = sec := rfl
theorem pairCodeEnv_one (r sec : Code) : pairCodeEnv r sec 1 = r := rfl

theorem pairCodeEnv_denote (r sec : Code) :
    (fun i => Behavior.ofCode (pairCodeEnv r sec i)) =
      Behavior.pairEnv (Behavior.ofCode r) (Behavior.ofCode sec) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun k => Fin.elim0 k) j

namespace HeadExpr

def stateCallback (t : HeadExpr (Fin 2)) (args : List (HeadExpr (Fin 2))) : Behavior :=
  Algebra.denote ((args.map HeadExpr.toExpr).foldl Expr.app t.toExpr).abstractAll

theorem stateCallback_apply (t : HeadExpr (Fin 2)) (args : List (HeadExpr (Fin 2)))
    (r s : Behavior) : Behavior.app (Behavior.app (t.stateCallback args) r) s =
      t.evalStack (Behavior.pairEnv r s) args := by
  have hh := Expr.abstractAll_apply ((args.map HeadExpr.toExpr).foldl Expr.app t.toExpr)
    (Behavior.pairEnv r s)
  change Behavior.app (Behavior.app (t.stateCallback args) r) s = _ at hh
  rw [Expr.eval_foldl_app, HeadExpr.eval_toExpr] at hh
  simpa only [HeadExpr.evalStack, List.map_map, Function.comp_def, HeadExpr.eval_toExpr] using hh

theorem evalStack_instantiate {α : Type} (env : α → Code) (t : HeadExpr α) (args : List (HeadExpr α)) :
    t.evalStack (fun i => Behavior.ofCode (env i)) args =
      Behavior.ofCode ((t.instantiate env).applyArgs (args.map (HeadExpr.instantiate env))) := by
  rw [Behavior.ofCode_applyArgs, HeadExpr.evalStack, ← HeadExpr.eval_instantiate]
  congr 1
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro a _ha
  exact HeadExpr.eval_instantiate env a

theorem state_ne_bot_of_within (t : HeadExpr (Fin 2)) (args : List (HeadExpr (Fin 2)))
    (r sec : Code) {fuel : Nat}
    (h : Within fuel (t.instantiate (pairCodeEnv r sec)) (args.map (HeadExpr.instantiate (pairCodeEnv r sec)))) :
    t.evalStack (Behavior.pairEnv (Behavior.ofCode r) (Behavior.ofCode sec)) args ≠ ⊥ := by
  rw [← pairCodeEnv_denote, evalStack_instantiate]
  apply (Behavior.converges_iff_ne_bot _).mp
  apply (converges_applyArgs _ _).mpr
  exact ⟨0, by simpa only [List.replicate_zero, List.append_nil] using h.succeeds⟩

end HeadExpr

namespace Behavior

theorem GeneratedPair.exact_state {p : PairData} (hp : GeneratedPair p)
    (t : HeadExpr (Fin 2)) (args : List (HeadExpr (Fin 2)))
    (h : t.evalStack (pairEnv p.1 p.2) args ≠ ⊥) :
    ∃ q : PairData, GeneratedPair q ∧ Algebra.comp q.1 q.2 = Algebra.denote .identity ∧
      t.evalStack (pairEnv q.1 q.2) args ≠ ⊥ := by
  have hh : app (evalAt (t.stateCallback args)) (Algebra.pair p.1 p.2) ≠ ⊥ := by
    rwa [evalAt_apply, pair_apply, HeadExpr.stateCallback_apply]
  obtain ⟨q, hq, he, hh⟩ := hp.exactDense (evalAt (t.stateCallback args)) hh
  refine ⟨q, hq, he, ?_⟩
  rwa [evalAt_apply, pair_apply, HeadExpr.stateCallback_apply] at hh

end Behavior

def ExactStateReconstruction (fuel : Nat) : Prop :=
  ∀ (t : HeadExpr (Fin 2)) (args : List (HeadExpr (Fin 2))) (r sec : Code),
    Algebra.Admissible (Behavior.ofCode r) (Behavior.ofCode sec) →
    Within fuel (t.instantiate (pairCodeEnv r sec)) (args.map (HeadExpr.instantiate (pairCodeEnv r sec))) →
      ∃ p : Behavior.PairData, Behavior.GeneratedPair p ∧
        Algebra.comp p.1 p.2 = Algebra.denote .identity ∧
          t.evalStack (Behavior.pairEnv p.1 p.2) args ≠ ⊥

/-- State reconstruction includes all pending arguments in the same witness. -/
theorem exact_callbacks_of_states (h : ∀ fuel, ExactStateReconstruction fuel) :
    ∀ b : Bohm 2, Behavior.ExactMayCovered (fun r s => b.denote (Behavior.pairEnv r s)) := by
  intro b r s hadm hobs
  induction r using Quotient.inductionOn with | h r
  induction s using Quotient.inductionOn with | h sec
  let code := Code.ofTerm b.bindAll.compile
  let t : HeadExpr (Fin 2) := .app (.app (.const code) (.var 1)) (.var 0)
  have hcb : Behavior.ofCode code = Behavior.normalCallback b :=
    (Behavior.denote_eq _).symm.trans (Bohm.denote_compile b.bindAll)
  have he (r' s' : Behavior) : t.eval (Behavior.pairEnv r' s') = b.denote (Behavior.pairEnv r' s') := by
    change Behavior.app (Behavior.app (Behavior.ofCode code) r') s' = _
    rw [hcb, Behavior.normalCallback_apply]
  have hn : Behavior.ofCode (t.instantiate (pairCodeEnv r sec)) ≠ ⊥ := by
    rw [← HeadExpr.eval_instantiate, pairCodeEnv_denote, he]
    exact hobs
  obtain ⟨arity, ha⟩ := (Behavior.converges_iff_ne_bot _).mpr hn
  obtain ⟨fuel, hf⟩ := ha.bounded
  let args : List (HeadExpr (Fin 2)) := List.replicate arity (.const .top)
  have hs : args.map (HeadExpr.instantiate (pairCodeEnv r sec)) = List.replicate arity .top := by
    simp only [args, List.map_replicate, HeadExpr.instantiate]
  obtain ⟨p, hp, hex, hh⟩ := h fuel t args r sec hadm (by rwa [hs])
  refine ⟨p, hp, hex, ?_⟩
  intro hz
  change b.denote (Behavior.pairEnv p.1 p.2) = ⊥ at hz
  apply hh
  change Behavior.applyList (t.eval (Behavior.pairEnv p.1 p.2)) _ = ⊥
  rw [he, hz, Behavior.applyList_bot]

theorem Completion.ADefinable_of_state_reconstruction (h : ∀ fuel, ExactStateReconstruction fuel) :
    Completion.ADefinable := Completion.ADefinable_of_exact_callbacks (exact_callbacks_of_states h)

end Hstar.Observation
