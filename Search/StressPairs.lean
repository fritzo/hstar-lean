module

public import Hstar.Semi.Join
public import Hstar.ContinuationPairs
import Mathlib.Order.BoundedOrder.Lattice
import Hstar.AdjointPairs

/-! Checked stress pairs and observations for the completeness search. -/

@[expose] public section

namespace Hstar.Search

local notation "v0" => Expr.var none
local notation "v1" => Expr.var (some none)

def stressInner : Term := Expr.close (Expr.abstract (Expr.abstract
  (.app (.app (.app (.app v1 (.const .k)) (.const .lower)) (.const .bottom))
    (.app v0 (.const .top)))))

def stressCallback : Term := Expr.close (Expr.abstract (Expr.abstract
  (.app v1 (.app (.const stressInner) v0))))

/-- Gate the supplied function by i while keeping it strict at BOT. -/
def gatedInner : Term := Expr.close (Expr.abstract (Expr.abstract
  (.app (.app (.app (.app v1 (.const .k))
    (.app (.app (.const .b) v0) (.const .lower))) (.const .bottom))
    (.app v0 (.const .top)))))

def gatedCallback : Term := Expr.close (Expr.abstract (Expr.abstract
  (.app v1 (.app (.const gatedInner) v0))))

def roundtripCallback : Term := Expr.close (Expr.abstract (Expr.abstract
  (.app v1 (.app v0 (.const .identity)))))

def atIdentity : Term := Expr.close (Expr.abstract (.app v0 (.const .identity)))
def atK : Term := Expr.close (Expr.abstract (.app v0 (.const .k)))
def inject : Term := Expr.close (Expr.abstract (Expr.abstract
  (.app (.app v0 v1) (.const .bottom))))

def diagonal : Term := .app .w .identity

open Observation Behavior
open scoped Algebra

theorem atIdentity_apply (q : Behavior) :
    app (Algebra.denote atIdentity) q = app q (Algebra.denote .identity) :=
  Algebra.closed_abstract_apply _ q

theorem atK_apply (q : Behavior) : app (Algebra.denote atK) q = app q (Algebra.denote .k) :=
  Algebra.closed_abstract_apply _ q

theorem continuation_apply (x k : Behavior) :
    app (app (Algebra.denote (.app .c .identity)) x) k = app k x := by
  change (Algebra.denote .c : Behavior) ⬝ Algebra.denote .identity ⬝ x ⬝ k = k ⬝ x
  simp only [Algebra.c_apply, Algebra.identity_apply]

theorem inject_apply (x f : Behavior) :
    app (app (Algebra.denote inject) x) f = app (app f x) ⊥ := by
  change (Algebra.denote inject : Behavior) ⬝ x ⬝ f = _
  simp only [inject, Algebra.denote_close, Algebra.abstract_apply, Algebra.eval, Algebra.extend,
    denote_bottom]
  rfl

theorem typeRaising_exact :
    Algebra.comp (Algebra.denote atIdentity : Behavior) (Algebra.denote (.app .c .identity)) =
      Algebra.denote .identity := by
  apply ext
  intro x
  rw [Behavior.comp_apply, atIdentity_apply, continuation_apply, Behavior.identity_apply]

theorem atIdentity_eq_evalAt :
    (Algebra.denote atIdentity : Behavior) = Behavior.evalAt (Algebra.denote .identity) := by
  apply ext
  intro q
  rw [atIdentity_apply, Behavior.evalAt_apply]

theorem guardedTypeRaising_exact :
    Algebra.comp (Algebra.denote atIdentity : Behavior) (Algebra.denote Term.semiContinuation) =
      Algebra.denote .identity := by
  rw [atIdentity_eq_evalAt]
  exact Behavior.semiContinuation_exact

theorem wideGuardedTypeRaising_exact :
    Algebra.comp (Algebra.denote atIdentity : Behavior) (Algebra.denote Term.wideSemiContinuation) =
      Algebra.denote .identity := by
  rw [atIdentity_eq_evalAt]
  exact Behavior.wideSemiContinuation_exact

theorem projectionInjection_exact :
    Algebra.comp (Algebra.denote atK : Behavior) (Algebra.denote inject) = Algebra.denote .identity := by
  apply ext
  intro x
  rw [Behavior.comp_apply, atK_apply, inject_apply, Behavior.k_apply, Behavior.identity_apply]

theorem diagonalK_exact :
    Algebra.comp (Algebra.denote diagonal : Behavior) (Algebra.denote .k) =
      Algebra.denote .identity := by
  apply ext
  intro x
  rw [Behavior.comp_apply]
  change (Algebra.denote .w : Behavior) ⬝ Algebra.denote .identity ⬝ (Algebra.denote .k ⬝ x) =
    Algebra.denote .identity ⬝ x
  simp only [Algebra.w_apply, Algebra.identity_apply, Algebra.k_apply]

/-- This stress pair is fully covered, not merely on the sampled observations. -/
theorem diagonalK_le_generated :
    Algebra.pair (Algebra.denote diagonal : Behavior) (Algebra.denote .k) ≤ generatedPairs :=
  admissible_raise_pair_le_generated diagonalK_exact.le

theorem stressCallback_apply (r t : Behavior) :
    app (app (Algebra.denote stressCallback) r) t = app r (app (Algebra.denote stressInner) t) :=
  Algebra.closed_abstract_apply_two _ r t

theorem stressInner_apply (t i : Behavior) :
    app (app (Algebra.denote stressInner) t) i =
      app (app (app (app t (Algebra.denote .k)) lower) ⊥) (app i ⊤) := by
  change (Algebra.denote stressInner : Behavior) ⬝ t ⬝ i = _
  simp only [stressInner, Algebra.denote_close, Algebra.abstract_apply, Algebra.eval, Algebra.extend,
    denote_bottom, denote_top]
  rfl

theorem stress_typeRaising_top :
    app (app (Algebra.denote stressCallback) (Algebra.denote atIdentity))
      (Algebra.denote (.app .c .identity)) = ⊤ := by
  rw [stressCallback_apply, atIdentity_apply, stressInner_apply, continuation_apply,
    lower_apply, Behavior.k_apply, top_apply]

theorem gatedCallback_apply (r t : Behavior) :
    app (app (Algebra.denote gatedCallback) r) t = app r (app (Algebra.denote gatedInner) t) :=
  Algebra.closed_abstract_apply_two _ r t

theorem gatedInner_apply (t i : Behavior) :
    app (app (Algebra.denote gatedInner) t) i =
      app (app (app (app t (Algebra.denote .k)) (Algebra.comp i lower)) ⊥) (app i ⊤) := by
  change (Algebra.denote gatedInner : Behavior) ⬝ t ⬝ i = _
  simp only [gatedInner, Algebra.denote_close, Algebra.abstract_apply, Algebra.eval, Algebra.extend,
    denote_bottom, denote_top]
  rfl

theorem gated_typeRaising_top :
    app (app (Algebra.denote gatedCallback) (Algebra.denote atIdentity))
      (Algebra.denote (.app .c .identity)) = ⊤ := by
  rw [gatedCallback_apply, atIdentity_apply, gatedInner_apply, Algebra.identity_comp,
    continuation_apply, lower_apply, Behavior.k_apply, top_apply]

theorem gated_projectionInjection_top :
    app (app (Algebra.denote gatedCallback) (Algebra.denote atK)) (Algebra.denote inject) = ⊤ := by
  rw [gatedCallback_apply, atK_apply, gatedInner_apply, inject_apply, Behavior.comp_apply,
    Behavior.k_apply, lower_apply, Behavior.k_apply, top_apply]

/-- Adding one BOT probe makes the context reject the identity pair. -/
theorem stress_identity_bot :
    app (app (app (Algebra.denote stressCallback) (Algebra.denote .identity))
      (Algebra.denote .identity)) ⊥ = ⊥ := by
  rw [stressCallback_apply, Behavior.identity_apply, stressInner_apply, Behavior.identity_apply,
    k_apply, lower_apply, bot_apply, bot_apply]

theorem stressInner_post_join (i : Behavior) :
    app (app (Algebra.denote stressInner) (app (Algebra.denote .b) (Algebra.denote .joinArgs))) i =
      lower := by
  rw [stressInner_apply]
  change app (app (app (Algebra.comp (Algebra.denote .joinArgs) (Algebra.denote .k)) lower) ⊥)
    (app i ⊤) = lower
  rw [Behavior.comp_apply]
  exact (Algebra.joinArgs_apply (app (Algebra.denote .k) lower) (⊥ : Behavior) (app i ⊤)).trans
    (Algebra.k_apply lower ((⊥ : Behavior) ⊔ app i ⊤))

/-- A generated pair also passes the strengthened stress observation. -/
theorem stress_post_copy_join :
    app (app (app (app (Algebra.denote stressCallback)
      (app (Algebra.denote .b) (Algebra.denote .w)))
      (app (Algebra.denote .b) (Algebra.denote .joinArgs))) ⊥) ⊤ = ⊤ := by
  rw [stressCallback_apply]
  change app (app (Algebra.comp (Algebra.denote .w)
    (app (Algebra.denote stressInner) (app (Algebra.denote .b) (Algebra.denote .joinArgs)))) ⊥) ⊤ = ⊤
  rw [Behavior.comp_apply, stressInner_post_join]
  exact (Algebra.w_apply lower ⊤).trans (by
    change app (app lower ⊤) ⊤ = ⊤
    rw [lower_apply, top_apply, top_apply])

/-- Continuation injection violates the join invariant of the generated sections. -/
theorem continuation_not_preservesJoin :
    ¬ PreservesJoin (Algebra.denote (.app .c .identity) : Behavior) := by
  intro h
  let d : Behavior := app (Algebra.denote .w) (Algebra.denote .identity)
  have hd (x : Behavior) : app d x = app x x := by
    exact (Algebra.w_apply (Algebra.denote .identity : Behavior) x).trans
      (congrArg (fun f => app f x) (Algebra.identity_apply x))
  have he := congrArg (fun f => app f d)
    (h (Algebra.denote .k) (app (Algebra.denote .k) (Algebra.denote .identity)))
  rw [continuation_apply, sup_app, continuation_apply, continuation_apply] at he
  have ho := congrArg (fun f => app (app (app f ⊥) ⊥) ⊤) he
  simp only [hd, sup_app, Behavior.k_apply, Behavior.identity_apply,
    bot_sup_eq, sup_bot_eq] at ho
  exact Behavior.bot_ne_top ho.symm

/-- This rules out literal generation, not approximation by the aggregate. -/
theorem typeRaising_not_generated :
    ¬ GeneratedPair ((Algebra.denote atIdentity : Behavior), Algebra.denote (.app .c .identity)) :=
  fun h => continuation_not_preservesJoin h.preservesJoin.2

end Hstar.Search
