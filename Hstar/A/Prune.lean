module

public import Hstar.A.ScopedOrder
public import Hstar.A.StackLowering

/-! # Pruning joins under a shared pair before bracket abstraction

The comparison depth bounds each branch of proof search. The traversal
retains unsupported branches and never unfolds the recursive binder.
A supplied comparison procedure may use previously derived inequalities.
-/

@[expose] public section

namespace Hstar.ScopedOrder.Prune

open AStopping (Body)
open Observation (Behavior)
open Observation.Behavior

local notation "R" => (Expr.var 1 : Body)
local notation "S" => (Expr.var 0 : Body)
local notation "J" => (Expr.const Term.j : Body)

def callback (x : Body) : Behavior := Algebra.denote x.bindAll

private theorem atPair (x : Body) (r s : Behavior) :
    app (app (callback x) r) s = Algebra.eval (Fin.cases s (Fin.cases r Fin.elim0)) x := by
  exact Expr.bindAll_apply x (Fin.cases s (Fin.cases r Fin.elim0))

theorem callback_app (f x : Body) :
    callback (.app f x) = point (callback f) (callback x) := by
  apply ext; intro r; apply ext; intro s
  rw [point_apply, atPair, atPair, atPair]
  rfl

theorem callback_join (x y : Body) :
    callback (.app (.app J x) y) = callback x ⊔ callback y := by
  apply ext; intro r; apply ext; intro s
  rw [sup_app, sup_app, atPair, atPair, atPair]
  exact Algebra.j_apply _ _

theorem callback_retract (x : Body) :
    callback (.app R x) = retract (callback x) := by
  apply ext; intro r; apply ext; intro s
  rw [retract_apply, atPair, atPair]
  rfl

theorem callback_section (x : Body) :
    callback (.app S x) = sectionOf (callback x) := by
  apply ext; intro r; apply ext; intro s
  rw [sectionOf_apply, atPair, atPair]
  rfl

/-- A failed attempt carries no negative information. Proofs erase at run time. -/
abbrev Attempt (x y : Body) := Option (PLift (Below (callback x) (callback y)))

abbrev Solver := (x y : Body) → Attempt x y

def noHints : Solver := fun _ _ => none

def structural (tryChild : Solver) : Solver
  | .app (.app (.const .j) a) b, y => do
    let ha ← tryChild a y
    let hb ← tryChild b y
    return ⟨by rw [callback_join]; exact join_below ha.down hb.down⟩
  | .app (.var 1) (.app (.app (.const .j) a) b), y => do
    let ha ← tryChild (.app R a) y
    let hb ← tryChild (.app R b) y
    return ⟨by
      rw [callback_retract, callback_join]
      unfold Below
      rw [retract_join, ← callback_retract, ← callback_retract]
      exact join_below ha.down hb.down⟩
  | x, .app (.app (.const .j) a) b =>
    (tryChild x a).map (fun ha => ⟨by
      rw [callback_join]; exact ha.down.trans (of_le le_sup_left)⟩) <|>
    (tryChild x b).map (fun hb => ⟨by
      rw [callback_join]; exact hb.down.trans (of_le le_sup_right)⟩)
  | .app (.var 1) (.app (.var 0) a), y =>
    (tryChild a y).map fun ha => ⟨by
      rw [callback_retract, callback_section]
      exact (counit _).trans ha.down⟩
  | x, .app (.var 0) b =>
    (tryChild (.app R x) b).map fun hb => ⟨by
      rw [callback_section]
      apply (adjunction _ _).mp
      rw [← callback_retract]
      exact hb.down⟩
  | _, _ => none

def congruent (tryChild : Solver) : Solver
  | .app f x, .app g y => do
    let hf ← tryChild f g
    let hx ← tryChild x y
    return ⟨by rw [callback_app, callback_app]; exact hf.down.point_mono hx.down⟩
  | _, _ => none

def search (hints : Solver) : Nat → Solver
  | 0 => hints
  | fuel + 1 => fun x y =>
    if h : x = y then some ⟨by rw [h]; exact Below.refl _⟩
    else
      let child := search hints fuel
      hints x y <|> structural child x y <|> congruent child x y

/-- Equality with the pair available to every enclosing application. -/
abbrev Result (x : Body) := {y : Body // graph (callback x) = graph (callback y)}

def pruneRoot (solve : Solver) : (x : Body) → Result x
  | .app (.app (.const .j) a) b =>
    match solve a b with
    | some h => ⟨b, by
        rw [callback_join]
        exact le_antisymm (join_below h.down (.refl _)) (of_le le_sup_right)⟩
    | none =>
      match solve b a with
      | some h => ⟨a, by
          rw [callback_join]
          exact le_antisymm (join_below (.refl _) h.down) (of_le le_sup_left)⟩
      | none => ⟨_, rfl⟩
  | .app (.var 1) (.app (.var 0) a) => ⟨a, by
      rw [callback_retract, callback_section, cancellation]⟩
  | _ => ⟨_, rfl⟩

/-- One bottom-up sweep. Newly exposed expressions are considered at their parent. -/
def sweep (solve : Solver) : (x : Body) → Result x
  | .app f x =>
    let a := sweep solve f
    let b := sweep solve x
    let c := pruneRoot solve (.app a.val b.val)
    ⟨c.val, by
      refine Eq.trans ?_ c.property
      rw [callback_app, callback_app]
      exact le_antisymm (Below.point_mono a.property.le b.property.le)
        (Below.point_mono a.property.ge b.property.ge)⟩
  | _ => ⟨_, rfl⟩

/-- Reuse the stack eliminator after pruning. It retains A on a residual body. -/
def lower (solve : Solver) (x : Body) : Term := AStopping.lowerBody (sweep solve x).val

theorem lower_correct (solve : Solver) (x : Body) :
    (Algebra.denote (lower solve x) : Behavior) = app aConstructor (Algebra.denote x.bindAll) := by
  rw [lower, AStopping.lowerBody_correct]
  exact le_antisymm (Below.bind (sweep solve x).property.ge)
    (Below.bind (sweep solve x).property.le)

end Hstar.ScopedOrder.Prune
