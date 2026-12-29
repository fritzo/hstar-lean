module

public import Hstar.Oracle.InductiveReflection
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

/-! # Algebraic rules for total induction

Composition inserts the zero-set projection at the interface.
Induction is downward closed in observational order, invariant under
squaring, and admits rotation past a program preserving the full set.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Kernel
local notation "BOT" => embed (⊥ : Behavior)

def Total (f : Completion) := (operator f).lfp = Set.univ

def product (f g : Completion) := comp f (comp project g)

theorem operator_product (f g : Completion) :
    operator (product f g) = (operator f).comp (operator g) := by
  apply OrderHom.ext
  funext X
  change extent (app (product f g) (reprSet X)) = operator f (extent (app g (reprSet X)))
  rw [product, comp_apply, comp_apply, operator_at]

theorem total_iff (f : Completion) :
    Total f ↔ ∀ p, app project p ≤ app (step f) p → app project p ≤ app project BOT := by
  have full : extent BOT = Set.univ := Set.eq_univ_of_forall fun _ => bot_apply _
  have h := induction_iff f BOT
  rw [inductionTest, ← Reflection.entails_iff, full] at h
  simp only [Reflection.Entails, k_apply] at h
  rw [h]
  exact ⟨fun e => e ▸ Set.Subset.rfl, fun sub => Set.Subset.antisymm (Set.subset_univ _) sub⟩

variable {f g : Completion}

theorem Total.down (h : Total g) (le : f ≤ g) : Total f := by
  apply (total_iff f).mpr
  intro p hp
  apply (total_iff g).mp h p
  refine hp.trans ?_
  simp only [step, comp_apply]
  exact app_mono le_rfl (app_mono le le_rfl)

theorem Total.strict (h : Total f) : app (step f) BOT = app project BOT := by
  have full : extent BOT = Set.univ := Set.eq_univ_of_forall fun _ => bot_apply _
  rw [step, comp_apply, comp_apply, project_eq, ← operator_at, full, ← show (operator f).lfp = Set.univ from h,
    (operator f).map_lfp]

/-- Rotate the two factors when the new outside factor preserves the full set. -/
theorem Total.rotate (h : Total (product g f)) (hf : app (step f) BOT = app project BOT) :
    Total (product f g) := by
  have full : extent BOT = Set.univ := Set.eq_univ_of_forall fun _ => bot_apply _
  rw [step, comp_apply, comp_apply, project_eq, ← operator_at, full] at hf
  rw [Total, operator_product] at h
  rw [Total, operator_product, ← OrderHom.map_lfp_comp, h, hf]

/-- Checking every second step is equivalent to checking every step. -/
theorem total_square (f : Completion) : Total (product f f) ↔ Total f := by
  let F := operator f
  have e : (F.comp F).lfp = F.lfp := by
    apply le_antisymm
    · apply OrderHom.lfp_le_fixed
      change F (F F.lfp) = F.lfp
      rw [F.map_lfp, F.map_lfp]
    exact F.lfp_le_fixed (F.map_lfp_comp F)
  rw [Total, operator_product, e]
  rfl

/-- A two-step bound by an already covered operator suffices. -/
theorem Total.of_square_le (h : Total g) (le : product f f ≤ g) : Total f :=
  (total_square f).mp (h.down le)

theorem step_left (f p : Completion) :
    app project (app (step f) p) = app (step f) p := by
  rw [step, comp_apply, idem]

theorem step_right (f p : Completion) :
    app (step f) (app project p) = app (step f) p := by
  simp only [step, comp_apply, idem]

/-- Transport induction by a simulation. The second map reflects coverage
by taking the full set to itself and mapping the image back inside the source. -/
theorem Total.simulate {r l : Completion} (h : Total g)
    (sim : comp (step r) (step f) ≤ comp (step g) (step r))
    (back : project ≤ comp (step l) (step r))
    (full : app (step l) BOT = app project BOT) : Total f := by
  apply (total_iff f).mpr
  intro p hp
  have sub : app (step r) p ≤ app project BOT := by
    have hs := app_mono sim (le_refl p)
    rw [comp_apply, comp_apply] at hs
    have hr := app_mono (le_refl (step r)) hp
    rw [step_right] at hr
    have premise := (total_iff g).mp h (app (step r) p)
    rw [step_left] at premise
    exact premise (hr.trans hs)
  have e := app_mono back (le_refl p)
  rw [comp_apply] at e
  exact (e.trans (app_mono le_rfl sub)).trans_eq ((step_right _ _).trans full)

theorem total_constant (p : Completion) :
    Total (app (embed (Algebra.denote Term.k)) p) ↔ extent p = Set.univ := by
  let F := operator (app (embed (Algebra.denote Term.k)) p)
  have e : extent p = F.lfp := by
    refine Eq.trans ?_ F.map_lfp
    change extent p = extent (app (app _ p) (reprSet F.lfp))
    rw [k_apply]
  exact congrArg (· = Set.univ) e.symm |>.to_iff

end Hstar.Observation.Completion.Kernel
