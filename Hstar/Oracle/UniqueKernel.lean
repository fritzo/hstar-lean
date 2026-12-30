module

public import Hstar.Oracle.UniqueSeed
public import Hstar.Oracle.ModalClosure
import Hstar.Oracle.CompletedLimits

/-! # Uniqueness with failing rows and quasi-commuting union
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Kernel

variable {f g : Completion}

theorem unique_step (f : Completion) : UniqueFix (step f) ↔
    ∀ X Y, operator f X ⊆ X → Y ⊆ operator f Y → Y ⊆ X := by
  constructor
  · intro u X Y hx hy
    rw [← repr_order]
    apply u
    · rw [step_at,extent_repr,repr_order]
      exact hx
    rw [step_at,extent_repr,repr_order]
    exact hy
  intro h x y hx hy
  rw [step_at] at hx hy
  have k := (project_order _ _).mp (app_mono le_rfl hx)
  have l := (project_order _ _).mp (app_mono le_rfl hy)
  rw [extent_repr] at k l
  exact hx.trans (((repr_order _ _).mpr ((operator f).mono (h _ _ k l))).trans hy)

theorem unique_extremes (f : Completion) :
    UniqueFix (step f) ↔ (operator f).lfp = (operator f).gfp := by
  rw [unique_step]
  refine ⟨fun h => le_antisymm ((operator f).lfp_le (operator f).map_gfp.le)
    (h _ _ (operator f).map_lfp.le (operator f).map_gfp.ge),?_⟩
  intro e X Y hx hy
  exact ((operator f).le_gfp hy).trans (e.ge.trans ((operator f).lfp_le hx))

theorem inter_sub (f : Completion) {X Y Z : Set ℕ} (h : X ∩ Y ⊆ Z) :
    operator f X ∩ operator f Y ⊆ operator f Z := by
  intro i hi
  rcases (operator_iff _).mp ⟨f,rfl⟩ i with n|⟨S,s⟩
  · exact (n _ hi.1).elim
  exact (s _).mpr fun j hj => h ⟨(s _).mp hi.1 hj,(s _).mp hi.2 hj⟩

theorem unique_restrict (u : UniqueFix (step f)) {X Y : Set ℕ}
    (hy : Y ⊆ operator f Y) (hx : Y ∩ operator f X ⊆ X) : Y ⊆ X := by
  let W := {i | i ∈ Y → i ∈ X}
  have e : operator f W ⊆ W := by
    intro i h k
    exact hx ⟨k,inter_sub f (X := W) (Y := Y) (fun _ b => b.1 b.2) ⟨h,hy k⟩⟩
  exact fun _ k => (unique_step _).mp u W Y e hy k k

theorem seeded_step (f : Completion) : Seeded (step f) ↔ UniqueFix (step f) := by
  refine ⟨Seeded.unique,?_⟩
  intro u x y hx hy
  rw [step_at] at hx hy
  have k := (project_order _ _).mp (app_mono le_rfl hx)
  have l := (project_order _ _).mp (app_mono le_rfl hy)
  rw [extent_join,extent_repr] at k
  rw [extent_repr] at l
  exact hx.trans (sup_le le_rfl (((repr_order _ _).mpr
    ((operator f).mono (unique_restrict u l k))).trans hy))

theorem unique_quasi (hf : UniqueFix (step f)) (hg : UniqueFix (step g))
    (le : step (product g f) ≤ step (product f (paths (f ⊔ g)))) :
    UniqueFix (step (f ⊔ g)) := by
  rw [unique_extremes]
  let F := operator (f ⊔ g)
  let X := F.lfp
  let Y := F.gfp
  have fix : X = operator f X ∩ operator g X := F.map_lfp.symm.trans (operator_join _ _ _)
  have e : Y = operator f Y ∩ operator g Y := F.map_gfp.symm.trans (operator_join _ _ _)
  have stable : operator f X ⊆ operator g (operator f X) := by
    have inv : X ⊆ operator (paths (f ⊔ g)) X := paths_greatest Set.Subset.rfl F.map_lfp.ge
    have c := (step_order _ _).mp le X
    rw [operator_product,operator_product] at c
    exact ((operator f).mono inv).trans c
  refine le_antisymm (F.lfp_le F.map_gfp.le) (unique_restrict hf (fun _ h => (e.le h).1) ?_)
  apply unique_restrict hg
  · exact fun _ h => inter_sub g Set.Subset.rfl ⟨(e.le h.1).2,stable h.2⟩
  exact fun _ h => fix.ge ⟨h.1.2,h.2⟩

end Hstar.Observation.Completion.Kernel
