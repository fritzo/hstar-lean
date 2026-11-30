module

public import Hstar.A.Applications
public import Hstar.Polynomial.Types
import Hstar.A.Join

/-!
# A syntactic sufficient condition for join preservation

There is one distinguished hole. It may occur on the function side of
application, under lambda and joins, or as the argument of a certified
join-preserving finite operator. Ordinary fixed expressions contain no hole.
`mapExpr` accepts any expression proved to preserve joins in every
environment; `joinBoth` permits the hole in both joined contexts, and
`fixed` permits a hole-free context. The grammar compiles through the
existing verified bracket abstraction.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)
open Observation.Behavior

inductive JoinOperator where
  | identity | bottom | top | constant | copy
  | polynomial : List Nat → JoinOperator

def JoinOperator.term : JoinOperator → Term
  | .identity => .identity
  | .bottom => .bottom
  | .top => .top
  | .constant => .k
  | .copy => .w
  | .polynomial ns => Polynomial.rawTerm (fun i : Fin ns.length => ns.get i)

theorem JoinOperator.preservesJoin (op : JoinOperator) :
    PreservesJoin (Algebra.denote op.term) := by
  cases op with
  | identity => exact identity_preservesJoin
  | bottom => simpa only [JoinOperator.term, denote_bottom] using bot_preservesJoin
  | top => simpa only [JoinOperator.term, denote_top] using top_preservesJoin
  | constant => exact k_preservesJoin
  | copy => exact copy_preservesJoin
  | polynomial ns => exact Polynomial.raw_preservesJoin _

inductive JoinContext : Type → Type 1 where
  | hole {α : Type} : JoinContext α
  | fixed {α : Type} : Expr α → JoinContext α
  | appLeft {α : Type} : JoinContext α → Expr α → JoinContext α
  | map {α : Type} : JoinOperator → JoinContext α → JoinContext α
  | mapExpr {α : Type} (f : Expr α)
      (preserves : ∀ env : α → Behavior, PreservesJoin (Algebra.eval env f)) :
      JoinContext α → JoinContext α
  | joinLeft {α : Type} : JoinContext α → Expr α → JoinContext α
  | joinRight {α : Type} : Expr α → JoinContext α → JoinContext α
  | joinBoth {α : Type} : JoinContext α → JoinContext α → JoinContext α
  | lam {α : Type} : JoinContext (Option α) → JoinContext α

namespace JoinContext

def swap {α : Type} : Option (Option α) → Option (Option α)
  | none => some none
  | some none => none
  | some (some a) => some (some a)

/-- none is the hole; some variables belong to the ordinary environment. -/
def compile {α : Type} : JoinContext α → Expr (Option α)
  | .hole => .var none
  | .fixed t => t.rename some
  | .appLeft c x => .app c.compile (x.rename some)
  | .map op c => .app (.const op.term) c.compile
  | .mapExpr f _ c => .app (f.rename some) c.compile
  | .joinLeft c x => .app (.app (.const .j) c.compile) (x.rename some)
  | .joinRight x c => .app (.app (.const .j) (x.rename some)) c.compile
  | .joinBoth c d => .app (.app (.const .j) c.compile) d.compile
  | .lam c => (c.compile.rename swap).abstract

def eval {α : Type} (c : JoinContext α) (env : α → Behavior) (x : Behavior) : Behavior :=
  Algebra.eval (Algebra.extend env x) c.compile

theorem lam_apply {α : Type} (c : JoinContext (Option α)) (env : α → Behavior)
    (x y : Behavior) : app ((lam c).eval env x) y = c.eval (Algebra.extend env y) x := by
  change Algebra.app (Algebra.eval (Algebra.extend env x) _) y = _
  rw [compile, Algebra.abstract_apply, Algebra.eval_rename]
  congr 1
  funext i
  cases i with
  | none => rfl
  | some i => cases i <;> rfl

theorem eval_appLeft {α : Type} (c : JoinContext α) (t : Expr α)
    (env : α → Behavior) (x : Behavior) :
    (appLeft c t).eval env x = app (c.eval env x) (Algebra.eval env t) := by
  simp only [eval, compile, Algebra.eval, Algebra.eval_rename, Algebra.extend]
  rfl

theorem eval_joinLeft {α : Type} (c : JoinContext α) (t : Expr α)
    (env : α → Behavior) (x : Behavior) :
    (joinLeft c t).eval env x = c.eval env x ⊔ Algebra.eval env t := by
  simp only [eval, compile, Algebra.eval, Algebra.j_apply, Algebra.eval_rename, Algebra.extend]

theorem eval_joinRight {α : Type} (c : JoinContext α) (t : Expr α)
    (env : α → Behavior) (x : Behavior) :
    (joinRight t c).eval env x = Algebra.eval env t ⊔ c.eval env x := by
  simp only [eval, compile, Algebra.eval, Algebra.j_apply, Algebra.eval_rename, Algebra.extend]

theorem eval_sup {α : Type} (c : JoinContext α) (env : α → Behavior) (x y : Behavior) :
    c.eval env (x ⊔ y) = c.eval env x ⊔ c.eval env y := by
  induction c with
  | hole => rfl
  | fixed t =>
    simp only [eval, compile, Algebra.eval_rename]
    exact (sup_idem _).symm
  | appLeft c t ih =>
    simp only [eval_appLeft, ih, sup_app]
  | map op c ih =>
    change app (Algebra.denote op.term) (c.eval env (x ⊔ y)) = _
    rw [ih, op.preservesJoin]
    rfl
  | mapExpr f hf c ih =>
    have he (z : Behavior) : (mapExpr f hf c).eval env z =
        app (Algebra.eval env f) (c.eval env z) := by
      simp only [eval, compile, Algebra.eval, Algebra.eval_rename, Algebra.extend]
      rfl
    rw [he, he, he, ih, hf env]
  | joinLeft c t ih =>
    simp only [eval_joinLeft, ih]
    rw [sup_sup_sup_comm, sup_idem]
  | joinRight t c ih =>
    simp only [eval_joinRight, ih]
    rw [sup_sup_sup_comm, sup_idem]
  | joinBoth c d ihc ihd =>
    have he (z : Behavior) : (joinBoth c d).eval env z = c.eval env z ⊔ d.eval env z :=
      Algebra.j_apply _ _
    rw [he, he, he, ihc, ihd]
    exact sup_sup_sup_comm _ _ _ _
  | lam c ih =>
    apply ext
    intro z
    rw [lam_apply, sup_app, lam_apply, lam_apply]
    exact ih (Algebra.extend env z)

/-- The environment-relative premise needed at a variable argument site.
It certifies this application only, without inferring how the variable was bound. -/
theorem variable_map_sup {α : Type} (v : α) (c : JoinContext α)
    (env : α → Behavior) (hv : PreservesJoin (env v)) (x y : Behavior) :
    app (env v) (c.eval env (x ⊔ y)) =
      app (env v) (c.eval env x) ⊔ app (env v) (c.eval env y) := by
  rw [eval_sup, hv]

def function {α : Type} (c : JoinContext α) (env : α → Behavior) : Behavior :=
  Algebra.eval env c.compile.abstract

theorem function_apply {α : Type} (c : JoinContext α) (env : α → Behavior) (x : Behavior) :
    app (c.function env) x = c.eval env x := Algebra.abstract_apply _ _ _

theorem preservesJoin {α : Type} (c : JoinContext α) (env : α → Behavior) :
    PreservesJoin (c.function env) := by
  intro x y
  simp only [function_apply, eval_sup]

theorem aBind_comm {α : Type} (c : JoinContext α) (env : α → Behavior) (f k : Behavior)
    (hk : ∀ r s, app (app k r) s = c.eval env (app (app f r) s)) :
    c.eval env (app aConstructor f) = app aConstructor k := by
  rw [← function_apply]
  apply aBind_preservesJoin_comm f _ k (c.preservesJoin env)
  intro r s
  rw [function_apply]
  exact hk r s

end JoinContext
end Hstar
