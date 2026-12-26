module

public import Hstar.A.Applications
public import Hstar.ClosedLambda
import Hstar.A.Reduction
import Hstar.A.Basis
import Hstar.A.Unit
import Hstar.BasicTypes

/-!
# Comparing two callbacks under one A binder

The graph passes the same pair and the result to a continuation. Its order
is a precongruence for pointwise application. Plain comparison after binding
forgets the correlation, as witnessed by `forgetful_counterexample`.
-/

@[expose] public section
namespace Hstar.ScopedOrder

open Observation (Behavior)
open Observation.Behavior
open ClosedLambda (lam3 cst)
open scoped ClosedLambda

local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "A" => aConstructor
local notation "TOP" => (Top.top : Behavior)
local notation "BOT" => (Bot.bot : Behavior)

/-- Application of two callbacks at the same pair. -/
def pointTerm : Term := ((v3 ⋆ v1 ⋆ v0 ⋆ (v2 ⋆ v1 ⋆ v0)) : Expr (Fin 4)).bindAll

/-- Pass the pair and callback result together to a continuation. -/
def graphTerm : Term := ((v0 ⋆ v2 ⋆ v1 ⋆ (v3 ⋆ v2 ⋆ v1)) : Expr (Fin 4)).bindAll

def point (f x : Behavior) : Behavior := app (app (Algebra.denote pointTerm) f) x

def graph (x : Behavior) : Behavior := app A (app (Algebra.denote graphTerm) x)

def const (x : Behavior) : Behavior := app K (app K x)

def retract (x : Behavior) : Behavior := point K x
def sectionOf (x : Behavior) : Behavior := point (app K I) x

/-- An ordinary closed comparison, even though both callbacks may use both fields. -/
def Below (x y : Behavior) : Prop := graph x ≤ graph y

local infix:50 " ≼ " => Below

theorem point_apply (f x r s : Behavior) :
    app (app (point f x) r) s = app (app (app f r) s) (app (app x r) s) := by
  exact Expr.bindAll_apply ((v3 ⋆ v1 ⋆ v0 ⋆ (v2 ⋆ v1 ⋆ v0)) : Expr (Fin 4))
    (Fin.cases s (Fin.cases r (Fin.cases x (Fin.cases f Fin.elim0))))

theorem graph_apply (x k : Behavior) : app (graph x) k = app A (point k x) := by
  apply aBind_head
  intro r s
  rw [point_apply]
  symm
  exact Expr.bindAll_apply ((v0 ⋆ v2 ⋆ v1 ⋆ (v3 ⋆ v2 ⋆ v1)) : Expr (Fin 4))
    (Fin.cases k (Fin.cases s (Fin.cases r (Fin.cases x Fin.elim0))))

theorem const_apply (x r s : Behavior) : app (app (const x) r) s = x := by
  rw [const, k_apply, k_apply]

theorem retract_apply (x r s : Behavior) :
    app (app (retract x) r) s = app r (app (app x r) s) := by
  rw [retract, point_apply, k_apply]

theorem sectionOf_apply (x r s : Behavior) :
    app (app (sectionOf x) r) s = app s (app (app x r) s) := by
  rw [sectionOf, point_apply, k_apply, Behavior.identity_apply]

theorem below_iff (x y : Behavior) :
    x ≼ y ↔ ∀ k, app A (point k x) ≤ app A (point k y) := by
  simp_rw [← graph_apply]
  exact ⟨fun h _ => app_mono h le_rfl, le_of_app_le⟩

theorem of_instances {x y : Behavior}
    (h : ∀ r s, Algebra.Admissible r s → app (app x r) s ≤ app (app y r) s) : x ≼ y := by
  apply (below_iff _ _).mpr
  intro k
  apply (aConstructor_head_le_iff _ [] _).mpr
  intro r s hrs
  refine le_trans ?_ (aBind_instance_le _ [] hrs)
  simp only [applyList, point_apply]
  exact app_mono le_rfl (h r s hrs)

variable {x y z f g : Behavior}

theorem Below.refl (x : Behavior) : x ≼ x := le_refl (graph x)

theorem Below.trans (h : x ≼ y) (k : y ≼ z) : x ≼ z := le_trans h k

theorem Below.bind (h : x ≼ y) : app A x ≤ app A y := by
  have he (u : Behavior) : point (const I) u = u := by
    apply ext; intro r; apply ext; intro s
    rw [point_apply, const_apply, Behavior.identity_apply]
  simpa only [he] using (below_iff _ _).mp h (const I)

/-- A constant target turns the scoped comparison into the usual upper bound. -/
theorem below_const_iff (x z : Behavior) : x ≼ const z ↔ app A x ≤ z := by
  constructor
  · intro h
    exact h.bind.trans_eq (aBind_constant _ _ (const_apply _))
  · intro h
    apply of_instances
    intro r s hrs
    rw [const_apply]
    exact (aBind_instance_le _ [] hrs).trans h

theorem bind_point_const (g x : Behavior) :
    app A (point g (const x)) = app (app A g) x := by
  symm
  apply aBind_head
  intro r s
  rw [point_apply, const_apply]

/-- A single graph comparison for membership in the least closure above
an arbitrary generator. This requires no closure certificate for A g. -/
theorem member_iff (g x : Behavior) :
    app (closure (app A g)) x = x ↔ point g (const x) ≼ const x := by
  rw [closure_eq_iff, below_const_iff, bind_point_const]

theorem raw_member_iff (g x : Behavior) (he : I ≤ app A g) :
    app (app A g) x = x ↔ point g (const x) ≼ const x := by
  rw [below_const_iff, bind_point_const]
  exact ⟨Eq.le, fun h => h.antisymm ((Behavior.identity_apply x).ge.trans (app_mono he le_rfl))⟩

/-- A scoped comparison survives application of a callback depending on the pair. -/
theorem replace {u v : Behavior} (h : x ≼ y)
    (F : Behavior)
    (hu : ∀ r s, app (app u r) s = app (app (app F r) s) (app (app x r) s))
    (hv : ∀ r s, app (app v r) s = app (app (app F r) s) (app (app y r) s)) :
    u ≼ v := by
  apply (below_iff _ _).mpr
  intro k
  let t := lam3 (cst k ⋆ v2 ⋆ v1 ⋆ (cst F ⋆ v2 ⋆ v1 ⋆ v0))
  have he (w r s : Behavior) : app (app (point t w) r) s =
      app (app (app k r) s) (app (app (app F r) s) (app (app w r) s)) := by
    rw [point_apply, ClosedLambda.lam3_apply]
    simp only [Algebra.eval, ClosedLambda.eval_cst]
    rfl
  have hx : point k u = point t x := by
    apply ext; intro r; apply ext; intro s
    rw [he, point_apply, hu]
  have hy : point k v = point t y := by
    apply ext; intro r; apply ext; intro s
    rw [he, point_apply, hv]
  rw [hx, hy]
  exact (below_iff _ _).mp h t

theorem Below.point_mono (hf : f ≼ g) (hx : x ≼ y) : point f x ≼ point g y := by
  refine Below.trans (y := point g x) ?_ (replace hx g (point_apply _ _) (point_apply _ _))
  let t := lam3 (v0 ⋆ (cst x ⋆ v2 ⋆ v1))
  have he (u r s : Behavior) : app (app (point u x) r) s =
      app (app (app t r) s) (app (app u r) s) := by
    rw [point_apply, ClosedLambda.lam3_apply]
    simp only [Algebra.eval, ClosedLambda.eval_cst]
    rfl
  exact replace hf t (he f) (he g)

theorem unit (x : Behavior) : x ≼ sectionOf (retract x) := by
  apply (below_iff _ _).mpr
  intro k
  let t := lam3 (cst k ⋆ v2 ⋆ v1 ⋆ (v0 ⋆ (cst x ⋆ v2 ⋆ v1)))
  have he (r s u : Behavior) : app (app (app t r) s) u =
      app (app (app k r) s) (app u (app (app x r) s)) := by
    rw [ClosedLambda.lam3_apply]
    simp only [Algebra.eval, ClosedLambda.eval_cst]
    rfl
  apply aBind_identity_le_unit t
  · intro r s; rw [point_apply, he, Behavior.identity_apply]
  · intro r s; rw [point_apply, he, Behavior.comp_apply, sectionOf_apply, retract_apply]

theorem counit (x : Behavior) : retract (sectionOf x) ≼ x := by
  apply of_instances
  intro r s hrs
  rw [retract_apply, sectionOf_apply]
  exact (Algebra.admissible_iff r s).mp hrs _

theorem adjunction (x y : Behavior) : retract x ≼ y ↔ x ≼ sectionOf y :=
  ⟨fun h => (unit x).trans ((Below.refl _).point_mono h),
   fun h => ((Below.refl _).point_mono h).trans (counit y)⟩

/-- Exact width witnesses give the reverse of the counit in this order. -/
theorem cancellation (x : Behavior) : graph (retract (sectionOf x)) = graph x := by
  apply le_antisymm (counit x)
  change x ≼ retract (sectionOf x)
  apply (below_iff _ _).mpr
  intro k
  apply (aConstructor_head_le_iff_widthPair _ [] _).mpr
  intro n
  refine le_trans ?_ (aBind_instance_le _ [] (widthPair_admissible n))
  simp only [applyList, point_apply, retract_apply, sectionOf_apply]
  rw [← Behavior.comp_apply (ASimpleIdentity.retract A n) (ASimpleIdentity.idSec n),
    retract_exact_of_le le_rfl, Behavior.identity_apply]

theorem of_le (h : x ≤ y) : x ≼ y :=
  of_instances fun _ _ _ => app_mono (app_mono h le_rfl) le_rfl

private theorem join_eq (x y : Behavior) :
    point (point (const (Algebra.denote .j)) x) y = x ⊔ y := by
  apply ext; intro r; apply ext; intro s
  rw [point_apply, point_apply, const_apply, j_apply, sup_app, sup_app]

theorem Below.join (h : x ≼ y) (k : f ≼ g) : x ⊔ f ≼ y ⊔ g := by
  rw [← join_eq, ← join_eq y]
  exact ((Below.refl _).point_mono h).point_mono k

theorem join_below (h : x ≼ z) (k : y ≼ z) : x ⊔ y ≼ z := by
  simpa only [sup_idem] using h.join k

/-- The adjunction gives a join law without assuming every concrete
retraction preserves joins. -/
theorem retract_join (x y : Behavior) :
    graph (retract (x ⊔ y)) = graph (retract x ⊔ retract y) := by
  apply le_antisymm
  · apply (adjunction _ _).mpr
    exact join_below ((adjunction _ _).mp (of_le le_sup_left))
      ((adjunction _ _).mp (of_le le_sup_right))
  · apply join_below
    · exact (Below.refl K).point_mono (of_le le_sup_left)
    · exact (Below.refl K).point_mono (of_le le_sup_right)

/-- This preorder contains every relation preserved by all pointwise
applications on the left and sound after closing the binder. -/
theorem greatest (R : Behavior → Behavior → Prop)
    (close : ∀ u v, R u v → app A u ≤ app A v)
    (map : ∀ k u v, R u v → R (point k u) (point k v)) (h : R x y) : x ≼ y :=
  (below_iff _ _).mpr fun k => close _ _ (map k _ _ h)

/-- Comparison under one binder is strictly stronger than comparison of
the two independently bound results. -/
theorem forgetful_counterexample :
    app A (const div) = app A K ∧ ¬ (const div ≼ K) := by
  refine ⟨(aBind_constant _ _ (const_apply _)).trans aConstructor_k.symm, fun h => ?_⟩
  have bad := (h.point_mono (Below.refl (sectionOf (const BOT)))).trans (counit _)
  have hp := (below_const_iff _ _).mp bad
  have hadm : Algebra.Admissible BOT TOP := by
    rw [Algebra.admissible_iff]
    intro x; exact (bot_apply _).le.trans _root_.bot_le
  have hh := (aBind_instance_le _ [] hadm).trans hp
  simp only [applyList, point_apply, const_apply, sectionOf_apply, top_apply, div_top] at hh
  exact not_le_of_gt bot_lt_top hh

end Hstar.ScopedOrder
