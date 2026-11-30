module

public import Hstar.Pair.HeadState
public import Hstar.Head.Specialization
import Hstar.Clocked.Projection
import Hstar.Head.SpineInversion

/-!
# Uniform cancellation contexts in the reconstruction induction

The newest variable is the payload; the other two are S and R. A context
whose outer retraction is uniformly below its payload has the same strict
computation decrease as direct cancellation. If exact pairs restore the
payload, the smaller witness restores the whole original machine state.
-/

@[expose] public section

namespace Hstar.Observation

def HeadExpr.fillPayload (ctx : HeadExpr (Fin 3)) (x : HeadExpr (Fin 2)) : HeadExpr (Fin 2) :=
  ctx.subst (Fin.cases x HeadExpr.var)

theorem HeadExpr.eval_fillPayload (ctx : HeadExpr (Fin 3)) (x : HeadExpr (Fin 2))
    (env : Fin 2 → Behavior) :
    (ctx.fillPayload x).eval env = ctx.eval (Fin.cases (x.eval env) env) := by
  rw [fillPayload, eval_subst]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem HeadExpr.instantiate_fillPayload (ctx : HeadExpr (Fin 3)) (x : HeadExpr (Fin 2))
    (env : Fin 2 → Code) :
    (ctx.fillPayload x).instantiate env = ctx.instantiate (Fin.cases (x.instantiate env) env) := by
  rw [fillPayload, instantiate_subst]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

structure RetractionContext (ctx : HeadExpr (Fin 3)) : Prop where
  below : ∀ r sec : Behavior, Algebra.Admissible r sec → ∀ x : Behavior,
    Behavior.app r (ctx.eval (Fin.cases x (Behavior.pairEnv r sec))) ≤ x
  exact : ∀ r sec : Behavior, Algebra.comp r sec = Algebra.denote .identity → ∀ x : Behavior,
    Behavior.app r (ctx.eval (Fin.cases x (Behavior.pairEnv r sec))) = x

theorem retraction_context_head_cost (ctx : HeadExpr (Fin 3))
    (hctx : RetractionContext ctx) (r sec : Code)
    (hadm : Algebra.Admissible (Behavior.ofCode r) (Behavior.ofCode sec))
    {fuel : Nat} {x : Code} {args : List Code}
    (hsource : Within fuel r (ctx.instantiate (Fin.cases x (pairCodeEnv r sec)) :: args)) :
    ∃ k, k < fuel ∧ Within k x args := by
  let m := args.length
  obtain ⟨inputs, hinputs⟩ := ReadbackScope.exists_reverse_ofFn (k := m) args rfl
  let σ : Fin 3 → HeadExpr (Fin (m + 1)) :=
    Fin.cases (.var (Fin.last m)) (fun i => .const (pairCodeEnv r sec i))
  let t : HeadExpr (Fin (m + 1)) := .const r
  let stack := ctx.subst σ :: (etaPending m).map HeadExpr.var
  have he (env : Fin (m + 1) → Behavior) :
      (ctx.subst σ).eval env = ctx.eval
        (Fin.cases (env (Fin.last m)) (Behavior.pairEnv (Behavior.ofCode r) (Behavior.ofCode sec))) := by
    rw [HeadExpr.eval_subst]
    congr 1
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (pairCodeEnv_denote r sec) j
  have hb (env : Fin (m + 1) → Behavior) :
      t.evalStack env stack ≤ Behavior.applyList (env (Fin.last m)) ((etaPending m).map env) := by
    change Behavior.applyList (Behavior.app (Behavior.ofCode r) ((ctx.subst σ).eval env)) _ ≤ _
    rw [he]
    simpa only [List.map_map, Function.comp_def, HeadExpr.eval] using
      Behavior.applyList_mono (hctx.below _ _ hadm (env (Fin.last m))) ((etaPending m).map env)
  have hs : stack.map (HeadExpr.instantiate (Fin.snoc inputs x)) =
      ctx.instantiate (Fin.cases x (pairCodeEnv r sec)) :: args := by
    simp only [stack, List.map_cons, HeadExpr.instantiate_subst]
    congr 1
    · congr 1
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      simp only [σ, Fin.cases_zero, HeadExpr.instantiate, Fin.snoc_last]
    · simp only [List.map_map, Function.comp_def, HeadExpr.instantiate]
      exact (Behavior.etaPending_values m inputs x).trans hinputs
  obtain ⟨k, _, hk, hlt⟩ := canonical_spine_cost fuel m t stack hb inputs x args
    (by rw [hinputs]; exact CostDemand.list_refl _ _) (by rwa [hs])
  refine ⟨k, hlt ?_, hk⟩
  intro i hi
  change (HeadExpr.const r : HeadExpr (Fin (m + 1))) = .var i at hi
  cases hi

theorem reconstruct_retraction_context (fuel : Nat)
    (ih : ∀ k, k < fuel → ExactStateReconstruction k)
    (ctx : HeadExpr (Fin 3)) (hctx : RetractionContext ctx)
    (x : HeadExpr (Fin 2)) (args : List (HeadExpr (Fin 2))) (r sec : Code)
    (hadm : Algebra.Admissible (Behavior.ofCode r) (Behavior.ofCode sec))
    (hsource : Within fuel r
      ((ctx.fillPayload x).instantiate (pairCodeEnv r sec) :: args.map (HeadExpr.instantiate (pairCodeEnv r sec)))) :
    ∃ p : Behavior.PairData, Behavior.GeneratedPair p ∧
      Algebra.comp p.1 p.2 = Algebra.denote .identity ∧
      (HeadExpr.var 1).evalStack (Behavior.pairEnv p.1 p.2) (ctx.fillPayload x :: args) ≠ ⊥ := by
  rw [HeadExpr.instantiate_fillPayload] at hsource
  obtain ⟨k, hk, hh⟩ := retraction_context_head_cost ctx hctx r sec hadm hsource
  obtain ⟨p, hp, he, hpos⟩ := ih k hk x args r sec hadm hh
  refine ⟨p, hp, he, ?_⟩
  change Behavior.applyList (Behavior.app p.1 ((ctx.fillPayload x).eval (Behavior.pairEnv p.1 p.2))) _ ≠ ⊥
  rw [HeadExpr.eval_fillPayload, hctx.exact _ _ he]
  exact hpos

theorem direct_retraction_context : RetractionContext (.app (.var 1) (.var 0)) := by
  constructor
  · intro r sec hadm x
    exact (Algebra.admissible_iff r sec).mp hadm x
  · intro r sec he x
    change Behavior.app r (Behavior.app sec x) = x
    have hh := congrArg (fun f : Behavior => Behavior.app f x) he
    simpa only [Behavior.comp_apply, Behavior.identity_apply] using hh

theorem double_retraction_context :
    RetractionContext (.app (.var 2) (.app (.var 1) (.app (.var 1) (.var 0)))) := by
  constructor
  · intro r sec hadm x
    change Behavior.app r (Behavior.app r (Behavior.app sec (Behavior.app sec x))) ≤ x
    have hi := (Algebra.admissible_iff r sec).mp hadm (Behavior.app sec x)
    exact (Behavior.app_mono le_rfl hi).trans ((Algebra.admissible_iff r sec).mp hadm x)
  · intro r sec he x
    change Behavior.app r (Behavior.app r (Behavior.app sec (Behavior.app sec x))) = x
    have hc (y : Behavior) : Behavior.app r (Behavior.app sec y) = y := by
      have hh := congrArg (fun f : Behavior => Behavior.app f y) he
      simpa only [Behavior.comp_apply, Behavior.identity_apply] using hh
    rw [hc, hc]

/-- Additional balanced calls can surround a context without changing the
payload at an exact witness. -/
theorem RetractionContext.surround {ctx : HeadExpr (Fin 3)} (h : RetractionContext ctx) :
    RetractionContext (.app (.var 1) (.app (.var 2) ctx)) := by
  constructor
  · intro r sec hadm x
    change Behavior.app r (Behavior.app sec (Behavior.app r (ctx.eval _))) ≤ x
    exact ((Algebra.admissible_iff r sec).mp hadm _).trans (h.below r sec hadm x)
  · intro r sec he x
    change Behavior.app r (Behavior.app sec (Behavior.app r (ctx.eval _))) = x
    rw [h.exact r sec he x]
    have hh := congrArg (fun f : Behavior => Behavior.app f x) he
    simpa only [Behavior.comp_apply, Behavior.identity_apply] using hh

def HeadExpr.replacePayload (ctx y : HeadExpr (Fin 3)) : HeadExpr (Fin 3) :=
  ctx.subst (Fin.cases y (fun i : Fin 2 => .var i.succ))

theorem HeadExpr.eval_replacePayload (ctx y : HeadExpr (Fin 3)) (env : Fin 3 → Behavior) :
    (ctx.replacePayload y).eval env = ctx.eval (Fin.cases (y.eval env) (fun i : Fin 2 => env i.succ)) := by
  rw [replacePayload, eval_subst]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- Add one R outside the context and one S around its payload. Starting
from S x, this handles Rⁿ (Sⁿ x) for every finite n. -/
theorem RetractionContext.nest {ctx : HeadExpr (Fin 3)} (h : RetractionContext ctx) :
    RetractionContext (.app (.var 2) (ctx.replacePayload (.app (.var 1) (.var 0)))) := by
  have he (r sec x : Behavior) :
      (ctx.replacePayload (.app (.var 1) (.var 0))).eval (Fin.cases x (Behavior.pairEnv r sec)) =
        ctx.eval (Fin.cases (Behavior.app sec x) (Behavior.pairEnv r sec)) := by
    rw [HeadExpr.eval_replacePayload]
    rfl
  constructor
  · intro r sec hadm x
    change Behavior.app r (Behavior.app r ((ctx.replacePayload _).eval _)) ≤ x
    rw [he]
    exact (Behavior.app_mono le_rfl (h.below r sec hadm (Behavior.app sec x))).trans
      ((Algebra.admissible_iff r sec).mp hadm x)
  · intro r sec hex x
    change Behavior.app r (Behavior.app r ((ctx.replacePayload _).eval _)) = x
    rw [he, h.exact r sec hex (Behavior.app sec x)]
    have hh := congrArg (fun f : Behavior => Behavior.app f x) hex
    simpa only [Behavior.comp_apply, Behavior.identity_apply] using hh

/-- Any closed identity implementation may expand a section context,
including finite eta-expansion operators. -/
theorem RetractionContext.identity_wrapper {ctx : HeadExpr (Fin 3)} (h : RetractionContext ctx)
    (code : Code) (hc : Behavior.ofCode code = Algebra.denote .identity) :
    RetractionContext (.app (.const code) ctx) := by
  constructor
  · intro r sec hadm x
    change Behavior.app r (Behavior.app (Behavior.ofCode code) (ctx.eval _)) ≤ x
    rw [hc, Behavior.identity_apply]
    exact h.below r sec hadm x
  · intro r sec he x
    change Behavior.app r (Behavior.app (Behavior.ofCode code) (ctx.eval _)) = x
    rw [hc, Behavior.identity_apply]
    exact h.exact r sec he x

end Hstar.Observation
