module

public import Hstar.Oracle.EnumeratedProjection
import Hstar.Oracle.UniqueGraph
public import Hstar.Oracle.TypedRules
public import Hstar.Oracle.UniqueFix
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.KernelOrder

/-! # Relations as programs on arbitrary discrete data

The name of a relation consumes a predicate on its targets. At a source
point it checks that predicate at every successor. Normalization makes
relational composition ordinary program composition.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.DataPrograms
open Generation (box box_at guard_apply)
local notation "DIV" => embed Behavior.div
open PredicateSpace
local notation "BOT" => embed (⊥ : Behavior)
local notation "C" => embed (Algebra.denote Term.c)

variable {α β γ : Type} (A : DataPrograms α) (B : DataPrograms β) (D : DataPrograms γ)
variable (R T : α → β → Prop) (S : β → γ → Prop)

def relTable :=
  ⨆ i, ⨆ j, ⨆ (_ : R i j),
    comp (app C (app A.test (A.point i))) (app box (B.point j))

private theorem reads : A.space.Box B.space (relTable A B R) R := by
  intro U i
  change app (app (relTable A B R) (B.space.name U)) (A.point i) = BOT ↔ _
  have e (j) : app (B.space.name U) (B.point j) = BOT ↔ j ∈ U :=
    Set.ext_iff.mp (B.space.read_name U) j
  simp only [relTable,iSup_app_left,comp_apply,tran_apply,box_at]
  constructor
  · intro h j k
    apply (e j).mp
    refine le_antisymm ?_ (embed_bot_le _)
    apply le_trans _ h.le
    apply le_iSup_of_le i
    apply le_iSup_of_le j
    apply le_iSup_of_le k
    rw [A.same,identity_apply]
  intro h
  refine le_antisymm (iSup_le fun l => iSup_le fun j => iSup_le fun k => ?_) (embed_bot_le _)
  by_cases a : l = i
  · rw [a,A.same,identity_apply,(e j).mpr (h j (a ▸ k))]
  rw [A.diff _ _ a,bot_apply]

/-- A completed name. No effectiveness assumption on the relation. -/
def rel := A.space.projection.norm B.space.projection (relTable A B R)

theorem rel_eq {f : Completion} (h : A.space.Box B.space f R) :
    A.rel B R = A.space.projection.norm B.space.projection f :=
  le_antisymm (((reads A B R).order h).mpr fun _ _ => id)
    ((h.order (reads A B R)).mpr fun _ _ => id)

theorem rel_le : A.rel B R ≤ A.rel B T ↔ ∀ i j, R i j → T i j :=
  (reads A B R).order (reads A B T)

theorem rel_injective : Function.Injective (A.rel B) := by
  intro r s h
  exact funext fun i => funext fun j => propext
    ⟨(A.rel_le B _ _).mp h.le i j,(A.rel_le B _ _).mp h.ge i j⟩

theorem rel_comp :
    comp (A.rel B R) (B.rel D S) = A.rel D (fun i k => ∃ j, R i j ∧ S j k) := by
  rw [rel_eq A D _ ((reads A B R).through (reads B D S)),Projection.norm_through]
  rfl

theorem project_join (p q : Completion) :
    app A.project (p ⊔ q) = app A.project p ⊔ app A.project q := by
  refine le_antisymm ?_ (sup_le (app_mono le_rfl le_sup_left) (app_mono le_rfl le_sup_right))
  apply le_of_app_le
  intro x
  simp only [project_at,restrict,comp_apply,Orbit.shift_at,guard_apply,A.enumerate,
    subs_apply,sup_app]
  apply iSup_le
  intro i
  by_cases e : app p (A.point i) = BOT
  · apply le_trans _ le_sup_right
    rw [e,sup_eq_right.mpr (embed_bot_le _)]
    apply le_iSup_of_le i
    exact le_rfl
  apply le_trans _ le_sup_left
  apply le_iSup_of_le i
  rw [Kernel.nonzero e]
  exact app_mono le_rfl (le_embed_top _)

theorem rel_fixed : A.space.projection.norm B.space.projection (A.rel B R) = A.rel B R :=
  Projection.norm_norm _ _ _

theorem rel_join :
    A.rel B R ⊔ A.rel B T = A.rel B (fun i j => R i j ∨ T i j) := by
  rw [rel_eq A B _ ((reads A B R).join (reads A B T))]
  unfold rel
  apply ext_app
  intro x
  simp only [Projection.norm_at,sup_app]
  exact (A.project_join _ _).symm

theorem rel_id : A.rel A Eq = A.project :=
  (A.rel_eq A _ (box_identity A.space)).trans (Projection.norm_identity _)

theorem rel_unique (e : α → α → Prop) :
    UniqueFix (A.rel A e) ↔ WellFounded (fun y x => e x y) :=
  (reads A A e).unique_iff.trans (reads A A e).wellFounded

theorem rel_at (p : Completion) (i : α) :
    app (app (A.rel B R) p) (A.point i) = BOT ↔ ∀ j, R i j → app p (B.point j) = BOT := by
  change i ∈ A.space.extent (app (A.rel B R) p) ↔ _
  rw [rel,PredicateSpace.norm_at,read_name]
  exact reads A B R _ i

end Hstar.Observation.Completion.DataPrograms
