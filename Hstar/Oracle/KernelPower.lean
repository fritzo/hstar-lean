module

public import Hstar.Oracle.KernelOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # A program retract for negative sets and universal comparison -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Kernel
open PartrecCompiler (num)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "G" => embed natGuard
local notation "B" => embed (Algebra.denote Term.b)
local notation "J" => embed (Algebra.denote Term.j)
local notation "DIV" => embed Behavior.div
local notation "E" => embed SystemF.Certificate.toChurch

/-- Normalize on numerical inputs, identifying all nonzero outputs. -/
def project := comp G (app B DIV)

def extent (p : Completion) : Set ℕ := {n | app p (embed (num n)) = BOT}

def reprSet (s : Set ℕ) := app project (comp (Church.reject s) E)

theorem project_at (p : Completion) : app project p = app G (comp DIV p) := by
  rw [project, comp_apply]
  rfl

theorem project_num (p : Completion) (n : ℕ) :
    app (app project p) (embed (num n)) = app DIV (app p (embed (num n))) := by
  rw [project_at, natGuard_num, comp_apply]

theorem normalize_zero (x : Completion) : app DIV x = BOT ↔ x = BOT := by
  constructor
  · intro e
    by_contra h
    exact Behavior.bot_ne_top (embedding.injective (e.symm.trans (nonzero h)))
  intro h
  rw [h, app_embed, Behavior.div_bot]

theorem extent_project (p : Completion) : extent (app project p) = extent p := by
  ext n
  change app (app project p) (embed (num n)) = BOT ↔ _
  rw [project_num, normalize_zero]
  rfl

theorem extent_repr (s : Set ℕ) : extent (reprSet s) = s := by
  rw [reprSet, extent_project]
  ext n
  change app (comp _ _) (embed (num n)) = BOT ↔ _
  rw [comp_apply, app_embed, SystemF.Certificate.toChurch_num]
  exact Church.reject_at s n

theorem project_order (p q : Completion) :
    app project p ≤ app project q ↔ extent q ⊆ extent p := by
  rw [project_at, project_at, natGuard_le]
  simp only [comp_apply, implies, normalize_zero]
  exact ⟨fun h _ => h _,fun h _ e => h e⟩

theorem project_eq (p q : Completion) :
    app project p = app project q ↔ extent p = extent q := by
  rw [le_antisymm_iff, project_order, project_order, and_comm]
  exact Set.Subset.antisymm_iff.symm

theorem idem (p : Completion) : app project (app project p) = app project p :=
  (project_eq _ _).mpr (extent_project p)

theorem repr_extent (p : Completion) : reprSet (extent p) = app project p := by
  have e := (project_eq _ _).mpr (extent_repr (extent p))
  exact (idem _).symm.trans e

theorem repr_order (s t : Set ℕ) : reprSet t ≤ reprSet s ↔ s ⊆ t := by
  rw [← extent_repr s, ← extent_repr t, repr_extent, repr_extent, project_order]

theorem fixed (p : Completion) :
    app project p = p ↔ ∃ s, reprSet s = p := by
  refine ⟨fun h => ⟨_,(repr_extent p).trans h⟩,?_⟩
  rintro ⟨s,rfl⟩
  exact idem _

theorem extent_join (p q : Completion) : extent (p ⊔ q) = extent p ∩ extent q := by
  ext n
  change app (p ⊔ q) (embed (num n)) = BOT ↔ _ ∧ _
  rw [sup_app]
  constructor
  · intro h
    exact ⟨le_antisymm (le_sup_left.trans h.le) (embed_bot_le _),
      le_antisymm (le_sup_right.trans h.le) (embed_bot_le _)⟩
  rintro ⟨h,e⟩
  change app p (embed (num n)) = BOT at h
  change app q (embed (num n)) = BOT at e
  rw [h, e, sup_idem]

theorem inter (s t : Set ℕ) :
    reprSet (s ∩ t) = app project (reprSet s ⊔ reprSet t) := by
  rw [← repr_extent, extent_join, extent_repr, extent_repr]

/-- Ordinary comparison after precomposition binds an arbitrary subset. -/
theorem universal (f g : Completion) :
    comp f project ≤ comp g project ↔ ∀ s, app f (reprSet s) ≤ app g (reprSet s) := by
  constructor
  · intro h s
    have e := app_mono h (le_refl (reprSet s))
    rw [comp_apply, comp_apply, (fixed _).mpr ⟨s,rfl⟩] at e
    exact e
  intro h
  apply le_of_app_le
  intro x
  rw [comp_apply, comp_apply, ← repr_extent]
  exact h _

def subsets (p : Completion) := comp project (app J p)

theorem subsets_at (p x : Completion) :
    app (subsets p) x = reprSet (extent p ∩ extent x) := by
  rw [subsets, comp_apply, j_apply, ← repr_extent, extent_join]

theorem bounded (p f g : Completion) :
    comp f (subsets p) ≤ comp g (subsets p) ↔
      ∀ s, s ⊆ extent p → app f (reprSet s) ≤ app g (reprSet s) := by
  constructor
  · intro h s hs
    have e := app_mono h (le_refl (reprSet s))
    rw [comp_apply, comp_apply, subsets_at, extent_repr, Set.inter_eq_self_of_subset_right hs] at e
    exact e
  intro h
  apply le_of_app_le
  intro x
  rw [comp_apply, comp_apply, subsets_at]
  exact h _ Set.inter_subset_left

theorem no_complement : ¬ ∃ f, ∀ s, extent (app f (reprSet s)) = sᶜ := by
  rintro ⟨f,h⟩
  have e := (project_order _ _).mp (app_mono (le_refl project)
    (app_mono (le_refl f) ((repr_order ∅ Set.univ).mpr (Set.empty_subset _))))
  rw [h, h] at e
  exact e (show 0 ∈ (∅ : Set ℕ)ᶜ from fun a => a) (Set.mem_univ _)

end Hstar.Observation.Completion.Kernel
