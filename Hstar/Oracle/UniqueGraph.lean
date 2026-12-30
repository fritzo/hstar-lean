module

public import Hstar.Oracle.UniqueSeed
public import Hstar.Oracle.TypedRules
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.UniqueProjection

/-! # Well-foundedness as uniqueness on predicate projections
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.PredicateSpace.Box
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

variable {α : Type} {A : PredicateSpace α} {f : Completion} {R : α → α → Prop}

theorem induct (b : A.Box A f R) (t : A.projection.Total f)
    {P : α → Prop} (step : ∀ x, (∀ y, R x y → P y) → P x) (x : α) : P x := by
  have h : A.op A f {x | P x} ⊆ {x | P x} := fun i e => step i ((b _ i).mp e)
  apply (A.op A f).lfp_le h
  rw [(A.total_iff _).mp t]
  exact Set.mem_univ _

theorem wellFounded (b : A.Box A f R) :
    A.projection.Total f ↔ WellFounded (fun j i => R i j) := by
  constructor
  · intro t
    exact ⟨b.induct t Acc.intro⟩
  intro h
  rw [total_iff]
  apply Set.eq_univ_of_forall
  intro i
  apply h.induction i
  intro j ih
  exact (A.op A f).map_lfp.le ((b _ _).mpr ih)

theorem base (b : A.Box A f R) :
    app (A.projection.norm A.projection f) BOT = A.projection.base := by
  have e : A.op A f (A.extent BOT) = A.extent BOT := by
    ext i
    exact iff_of_true ((b _ _).mpr fun j _ => bot_apply _) (bot_apply _)
  rw [norm_at,e,name_read]
  rfl

theorem unique_iff (b : A.Box A f R) :
    UniqueFix (A.projection.norm A.projection f) ↔ A.projection.Total f := by
  rw [Projection.total_iff_unique,and_iff_left b.base]

theorem seeded_iff (b : A.Box A f R) :
    Seeded (A.projection.norm A.projection f) ↔ A.projection.Total f := by
  refine ⟨fun s => b.unique_iff.mp s.unique,?_⟩
  intro t x y hx hy
  rw [norm_at] at hx hy
  have yclosed : A.extent y ⊆ A.op A f (A.extent y) := by
    rw [← A.read_name (A.op A f (A.extent y))]
    exact (A.normalizes.order _ _).mp (app_mono le_rfl hy)
  have xc : A.extent y ∩ A.op A f (A.extent x) ⊆ A.extent x := by
    rw [← A.read_name (A.op A f (A.extent x)), ← zerosOn_join]
    exact (A.normalizes.order _ _).mp (app_mono le_rfl hx)
  have h : A.extent y ⊆ A.extent x := by
    intro i
    apply b.induct t (P := fun j => j ∈ A.extent y → j ∈ A.extent x)
    intro j ih e
    exact xc ⟨e,(b _ _).mpr fun k r => ih _ r ((b _ _).mp (yclosed e) _ r)⟩
  exact hx.trans (sup_le le_rfl (((A.name_order _ _).mpr ((A.op A f).monotone h)).trans hy))

end Hstar.Observation.Completion.PredicateSpace.Box
