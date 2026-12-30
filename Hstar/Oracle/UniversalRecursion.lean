module

public import Hstar.Oracle.UniqueRecursion
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.KernelPower
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.TypedRules
import Hstar.Oracle.UniqueGraph

/-! # One predicate recursion tests uniqueness of every local recursion
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.DataPrograms
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

variable {α : Type} {A : DataPrograms α} {r : Completion} {R : α → α → Prop}

theorem restrict_idem (A : DataPrograms α) (p : Completion) :
    app A.restrict (app A.restrict p) = app A.restrict p :=
  le_antisymm ((A.restrict_order _ _).mpr fun _ => (A.restrict_at _ _).le)
    ((A.restrict_order _ _).mpr fun _ => (A.restrict_at _ _).ge)

theorem restrict_norm (A : DataPrograms α) (r : Completion) :
    comp A.restrict (A.space.projection.norm A.space.projection r) =
    A.space.projection.norm A.space.projection r := by
  apply ext_app
  intro p
  rw [comp_apply,Projection.norm_at]
  change app A.restrict (app A.project _) = app A.project _
  rw [project_at,restrict_idem]

theorem depends_norm (b : A.space.Box A.space r R) :
    A.Depends R (A.space.projection.norm A.space.projection r) := by
  intro x y i h
  rw [Projection.norm_at,Projection.norm_at]
  change app (app A.project _) (A.point i) ≤ app (app A.project _) (A.point i)
  rw [project_point,project_point,Kernel.implies,Kernel.normalize_zero]
  have e (p : Completion) : app (app r (app A.space.projection.pr p)) (A.point i) = BOT ↔
      ∀ j, R i j → j ∈ A.space.extent p := by
    have k := b (A.space.extent p) i
    change app (app r (A.space.name _)) _ = BOT ↔ _ at k
    rw [PredicateSpace.name_read] at k
    exact k
  rw [e,e]
  intro k j hj
  exact le_antisymm ((h _ hj).trans_eq (k j hj)) (embed_bot_le _)

theorem all_unique (b : A.space.Box A.space r R) :
    WellFounded (fun j i => R i j) ↔
      ∀ f, A.Depends R f → UniqueFix (comp A.restrict f) := by
  refine ⟨fun w _ d => (d.seeded w).unique,fun h => b.wellFounded.mp (b.unique_iff.mp ?_)⟩
  simpa only [restrict_norm] using h _ (depends_norm b)

theorem all_seeded (b : A.space.Box A.space r R) :
    WellFounded (fun j i => R i j) ↔
      ∀ f, A.Depends R f → Seeded (comp A.restrict f) :=
  ⟨fun w _ d => d.seeded w,fun h => (all_unique b).mpr fun f d => (h f d).unique⟩

end Hstar.Observation.Completion.DataPrograms
