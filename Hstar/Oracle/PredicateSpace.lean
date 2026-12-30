module

public import Hstar.Oracle.ProjectionRules
public import Hstar.Oracle.ProjectionJoin
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Zero-set representations independent of the carrier

Preserving the zero set and reflecting reversed inclusion already
force idempotence and compatibility with joins. Realization of arbitrary
subsets is a separate semantic assumption. It makes the normalized
names into a copy of the opposite powerset order.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)

variable {α β γ : Type}

/-- Zero sets relative to a family of observations. -/
def zerosOn (x : α → Completion) (p : Completion) : Set α :=
  {i | app p (x i) = BOT}

theorem zerosOn_join (x : α → Completion) (p q : Completion) :
    zerosOn x (p ⊔ q) = zerosOn x p ∩ zerosOn x q := by
  ext i
  change app (p ⊔ q) _ = BOT ↔ app p _ = BOT ∧ app q _ = BOT
  rw [sup_app]
  exact ⟨fun h => ⟨le_antisymm (le_sup_left.trans h.le) (embed_bot_le _),
    le_antisymm (le_sup_right.trans h.le) (embed_bot_le _)⟩,
    fun ⟨a,b⟩ => by rw [a,b,sup_idem]⟩

structure Normalizes (x : α → Completion) (d : Completion) : Prop where
  preserves : ∀ p, zerosOn x (app d p) = zerosOn x p
  order : ∀ p q, app d p ≤ app d q ↔ zerosOn x q ⊆ zerosOn x p

namespace Normalizes

variable {x : α → Completion} {d : Completion}

theorem eq (h : Normalizes x d) (p q : Completion) :
    app d p = app d q ↔ zerosOn x p = zerosOn x q := by
  rw [le_antisymm_iff, h.order, h.order, and_comm]
  exact Set.Subset.antisymm_iff.symm

theorem idem (h : Normalizes x d) (p : Completion) : app d (app d p) = app d p :=
  (h.eq _ _).mpr (h.preserves p)

def projection (h : Normalizes x d) : Projection := ⟨d,h.idem⟩

theorem compatible (h : Normalizes x d) : h.projection.JoinCompatible := by
  intro u v
  change app d (app d u ⊔ app d v) = app d (u ⊔ v)
  rw [h.eq, zerosOn_join, zerosOn_join, h.preserves, h.preserves]

end Normalizes

structure PredicateSpace (α : Type) where
  point : α → Completion
  pr : Completion
  normalizes : Normalizes point pr
  realize : ∀ X : Set α, ∃ p, zerosOn point p = X

namespace PredicateSpace

variable (A : PredicateSpace α) (B : PredicateSpace β) (C : PredicateSpace γ)

def projection := A.normalizes.projection
abbrev extent := zerosOn A.point

def name (X : Set α) := app A.pr (A.realize X).choose

theorem read_name (X : Set α) : A.extent (A.name X) = X :=
  (A.normalizes.preserves _).trans (A.realize X).choose_spec

theorem name_read (p : Completion) : A.name (A.extent p) = app A.pr p :=
  (A.normalizes.eq _ _).mpr (A.realize _).choose_spec

theorem fixed_name (X : Set α) : app A.pr (A.name X) = A.name X := A.normalizes.idem _

theorem name_order (X Y : Set α) : A.name X ≤ A.name Y ↔ Y ⊆ X := by
  rw [← A.fixed_name X, ← A.fixed_name Y, A.normalizes.order]
  change A.extent (A.name Y) ⊆ A.extent (A.name X) ↔ _
  rw [read_name,read_name]

theorem name_injective : Function.Injective A.name := Function.LeftInverse.injective A.read_name

theorem point_injective : Function.Injective A.point := by
  intro i j e
  have h : i ∈ A.extent (A.name {i}) := by rw [read_name]; exact rfl
  have k : j ∈ A.extent (A.name {i}) := by
    change app _ (A.point j) = BOT
    rw [← e]
    exact h
  rw [read_name] at k
  exact Eq.symm k

theorem universal (f g : Completion) :
    comp f A.pr ≤ comp g A.pr ↔ ∀ X, app f (A.name X) ≤ app g (A.name X) := by
  constructor
  · intro h X
    simpa only [comp_apply, fixed_name] using app_mono h (le_refl (A.name X))
  intro h
  apply le_of_app_le
  intro p
  rw [comp_apply,comp_apply,← name_read]
  exact h _

def op (f : Completion) : Set β →o Set α where
  toFun X := A.extent (app f (B.name X))
  monotone' := by
    intro X Y h
    exact (A.normalizes.order _ _).mp (app_mono le_rfl (app_mono le_rfl ((B.name_order _ _).mpr h)))

theorem norm_at (f p : Completion) :
    app (A.projection.norm B.projection f) p = A.name (A.op B f (B.extent p)) := by
  change app _ _ = A.name (A.extent (app f (B.name (B.extent p))))
  rw [Projection.norm_at, A.name_read, B.name_read]
  rfl

theorem norm_order (f g : Completion) :
    A.projection.norm B.projection f ≤ A.projection.norm B.projection g ↔
      ∀ X, A.op B g X ⊆ A.op B f X := by
  constructor
  · intro h X
    have e := app_mono h (le_refl (B.name X))
    rw [norm_at,norm_at,read_name,name_order] at e
    exact e
  intro h
  apply le_of_app_le
  intro x
  rw [norm_at,norm_at,name_order]
  exact h _

theorem op_through (f g : Completion) :
    A.op C (B.projection.through f g) = (A.op B f).comp (B.op C g) := by
  apply OrderHom.ext
  funext X
  change A.extent (app (B.projection.through f g) (C.name X)) =
    A.extent (app f (B.name (B.extent (app g (C.name X)))))
  rw [Projection.through_at, B.name_read]
  rfl

theorem op_join (f g : Completion) (X : Set β) :
    A.op B (f ⊔ g) X = A.op B f X ∩ A.op B g X := by
  change zerosOn _ (app (f ⊔ g) _) = _
  rw [sup_app,zerosOn_join]
  rfl

theorem op_identity (X : Set α) : A.op A I X = X := by
  change A.extent (app I (A.name X)) = _
  rw [identity_apply,read_name]

theorem closed_iff (a b x : Completion) :
    A.projection.Closed B.projection a b x ↔
      B.op A a (A.extent x) ⊆ B.op A b (A.extent x) := by
  rw [Projection.Closed, norm_at,norm_at,name_order]

theorem generates_iff (a b p : Completion) :
    A.projection.Generates B.projection a b p ↔
      ∀ X, B.op A a X ⊆ B.op A b X → A.extent p ⊆ X := by
  have eq (x : Completion) : app A.projection.pr x ≤ app A.projection.pr p ↔
      A.extent p ⊆ A.extent x := A.normalizes.order _ _
  simp only [Projection.Generates, closed_iff, eq]
  constructor
  · intro h X
    simpa only [read_name] using h (A.name X)
  exact fun h _ => h _

theorem total_iff (f : Completion) :
    A.projection.Total f ↔ (A.op A f).lfp = Set.univ := by
  rw [← Projection.generates_total, generates_iff]
  have full : A.extent BOT = Set.univ := Set.eq_univ_of_forall fun _ => bot_apply _
  simp only [full,op_identity,Set.univ_subset_iff]
  exact ⟨fun h => h _ (A.op A f).map_lfp.le, fun h _ hx =>
    Set.univ_subset_iff.mp (h ▸ (A.op A f).lfp_le hx)⟩

end PredicateSpace
end Hstar.Observation.Completion
