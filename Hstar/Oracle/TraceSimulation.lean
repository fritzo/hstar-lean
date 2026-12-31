module

public import Hstar.Oracle.TraceNaturality
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.TraceComparison

/-! # A comparison between transitions is exactly a comparison of all observations -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.TraceTest
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)
variable {d e f g x y z w a b r : Completion}

open DataTerms (value)

theorem le₂ : f ≤ g ↔ ∀ a z, f •ₐ a •ₐ z ≤ g •ₐ a •ₐ z :=
  ⟨fun h a z => app_mono (app_mono h (le_refl a)) (le_refl z),
    fun h => le_of_app_le fun a => le_of_app_le (h a)⟩

theorem step_le :
    (B •ₐ r) ○ d ≤ (C •ₐ B •ₐ r) ○ e ↔ ∀ a z, r •ₐ (d •ₐ a •ₐ z) ≤ e •ₐ a •ₐ (r •ₐ z) := by
  rw [le₂]
  simp only [comp_apply,blue,pre]

theorem step_ge :
    (C •ₐ B •ₐ r) ○ e ≤ (B •ₐ r) ○ d ↔ ∀ a z, e •ₐ a •ₐ (r •ₐ z) ≤ r •ₐ (d •ₐ a •ₐ z) := by
  rw [le₂]
  simp only [comp_apply,blue,pre]

theorem run_mono (d : Completion) (i : x ≤ y) (l : List Completion) :
    run d x l ≤ run d y l := by
  induction l generalizing x y with
  | nil => exact i
  | cons a l ih => exact ih (app_mono le_rfl i)

theorem machine_left (d r f z : Completion) :
    ((value machine •ₐ d) ○ (C •ₐ B •ₐ r)) •ₐ f •ₐ z = record d (f ○ r) •ₐ z := by
  rw [comp_apply,pre,machine_at]

theorem machine_right (e r f z : Completion) :
    ((C •ₐ B •ₐ r) ○ (value machine •ₐ e)) •ₐ f •ₐ z = record e f •ₐ (r •ₐ z) := by
  rw [comp_apply,pre,comp_apply,machine_at]

theorem forward :
    (value machine •ₐ d) ○ (C •ₐ B •ₐ r) ≤ (C •ₐ B •ₐ r) ○ (value machine •ₐ e) ↔
      (B •ₐ r) ○ d ≤ (C •ₐ B •ₐ r) ○ e := by
  rw [le₂,step_le]
  simp only [machine_left,machine_right,comparison]
  simp only [comp_apply]
  constructor
  · intro i a z
    simpa only [run,identity_apply] using i I z [a]
  intro h f z l
  apply app_mono le_rfl
  induction l generalizing z with
  | nil => exact le_rfl
  | cons a l ih => exact (ih _).trans (run_mono e (h a z) l)

theorem backward :
    (C •ₐ B •ₐ r) ○ (value machine •ₐ e) ≤ (value machine •ₐ d) ○ (C •ₐ B •ₐ r) ↔
      (C •ₐ B •ₐ r) ○ e ≤ (B •ₐ r) ○ d := by
  rw [le₂,step_ge]
  simp only [machine_left,machine_right,comparison]
  simp only [comp_apply]
  constructor
  · intro i a z
    simpa only [run,identity_apply] using i I z [a]
  intro h f z l
  apply app_mono le_rfl
  induction l generalizing z with
  | nil => exact le_rfl
  | cons a l ih => exact (run_mono e (h a z) l).trans (ih _)

theorem exact_law :
    (value machine •ₐ d) ○ (C •ₐ B •ₐ r) = (C •ₐ B •ₐ r) ○ (value machine •ₐ e) ↔
      intertwines d e r := by
  rw [intertwines,le_antisymm_iff,forward,backward,le_antisymm_iff]

theorem faithful : value machine •ₐ d ≤ value machine •ₐ e ↔ d ≤ e := by
  have id (t : Completion) : C •ₐ B •ₐ I •ₐ t = t :=
    ext_app fun x => by rw [pre,comp_apply,identity_apply]
  have k := forward (r := I) (d := d) (e := e)
  rw [step_le] at k
  simp only [le₂ (f := (value machine •ₐ d) ○ (C •ₐ B •ₐ I)),comp_apply,id,identity_apply] at k
  rw [le₂,le₂ (f := d)]
  exact k

end Hstar.Observation.Completion.TraceTest
