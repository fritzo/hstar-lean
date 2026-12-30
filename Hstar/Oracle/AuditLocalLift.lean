module

public import Hstar.Oracle.AuditLocalBasis

/-! # Eliminating fresh probes using the algebra of unary programs

Represent a new variable by identity and every old value by a constant
program. The six equations are closed, so they hold again after this
change of algebra. Induction can therefore handle nested probes.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Audit.Basis
open Hstar.Algebra
variable {D : Type*} [CombinatoryAlgebra D] (h : Valid D)
local notation "v(" t ")" => (Algebra.denote t : D)

/-- The same carrier with pointwise application. -/
@[instance_reducible] def unary (h : Valid D) : CombinatoryAlgebra D where
  app f g := v(.s) ⬝ f ⬝ g
  s := v(.k) ⬝ v(.s)
  k := v(.k) ⬝ v(.k)
  j := v(.k) ⬝ v(.j)
  app_s := h.subst
  app_k := h.const

theorem unary_denote (t : Term) :
    @Algebra.denote D (unary h) t = v(.k) ⬝ v(t) := by
  induction t with
  | s | k | j => rfl
  | app f x i j =>
    change v(.s) ⬝ @Algebra.denote D (unary h) f ⬝ @Algebra.denote D (unary h) x = _
    rw [i,j,h.map]
    rfl

theorem unary_valid : @Valid D (unary h) := by
  intro i
  rw [unary_denote,unary_denote,h i]

def liftEnv (e : ℕ → D) (i : ℕ) := Function.update (fun j => v(.k) ⬝ e j) i v(.identity)

theorem unary_eval {i : ℕ} {x : Expr ℕ} (e : ℕ → D) (n : limit x ≤ i) :
    @Algebra.eval D (unary h) ℕ (liftEnv e i) x = v(.k) ⬝ Algebra.eval e x := by
  rw [liftEnv,@ignore D (unary h) _ _ i x n]
  clear n
  induction x with
  | var => rfl
  | const => exact unary_denote h _
  | app f x l r =>
    change v(.s) ⬝ @Algebra.eval D (unary h) ℕ _ f ⬝ @Algebra.eval D (unary h) ℕ _ x = _
    rw [l,r,h.map]
    rfl

theorem unary_probe {i : ℕ} {x : Expr ℕ} (e : ℕ → D) (n : limit x ≤ i) :
    @Algebra.eval D (unary h) ℕ (liftEnv e i) (.app x (.var i)) = Algebra.eval e x := by
  change v(.s) ⬝ @Algebra.eval D (unary h) ℕ (liftEnv e i) x ⬝ liftEnv e i i = _
  rw [unary_eval h e n,liftEnv,Function.update_self,h.eta]

include h in
theorem sound {x y} (d : Equal x y) (e : ℕ → D) :
    Algebra.eval e x = Algebra.eval e y := by
  induction d generalizing D with
  | refl => rfl
  | symm _ i => exact (i h e).symm
  | trans _ _ i j => exact (i h e).trans (j h e)
  | ap _ _ i j => exact congrArg₂ Algebra.app (i h e) (j h e)
  | expand => rfl
  | subst => exact Algebra.s_apply _ _ _
  | const => exact Algebra.k_apply _ _
  | top => exact h.top _
  | bottom => exact h.bot _
  | @probe x y i l r _ ih =>
    have m := @ih D (unary h) (unary_valid h) (liftEnv e i)
    rwa [unary_probe h e l,unary_probe h e r] at m

end Hstar.Observation.Completion.Reflection.Audit.Basis
