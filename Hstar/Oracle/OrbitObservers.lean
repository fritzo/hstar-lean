module

public import Hstar.Oracle.TraceComparison
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Observation domains and simulation without requiring canonical representatives -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.TraceTest
local infixl:70 " •ₐ " => app
local infixr:60 " ○ " => comp
local notation "I" => embed (Algebra.denote Term.identity)
local notation "C" => embed (Algebra.denote Term.c)
local notation "B" => embed (Algebra.denote Term.b)
variable {d e f g x y z w a b r : Completion}

/-- An order comparison sufficient and necessary for agreement in one direction. -/
def Observes (X : Set Completion) (r : Completion) : Prop :=
  ∀ f g, r •ₐ f ≤ r •ₐ g ↔ ∀ x ∈ X, f •ₐ x ≤ g •ₐ x

variable {X Z : Set Completion}

theorem Observes.eq (h : Observes X r) (f g : Completion) :
    r •ₐ f = r •ₐ g ↔ ∀ x ∈ X, f •ₐ x = g •ₐ x := by
  simp only [le_antisymm_iff,h f g,h g f,forall_and]

theorem Observes.image (h : Observes X r) (d : Completion) :
    Observes (app d '' X) (r ○ (C •ₐ B •ₐ d)) := by
  intro f g
  simp only [comp_apply,pre,h _ _,Set.forall_mem_image]

theorem observes_range (f : Completion) :
    Observes (Set.range (app f)) (C •ₐ B •ₐ f) := by
  intro u v
  simp only [pre,Set.forall_mem_range]
  exact ⟨fun h x => by simpa only [comp_apply] using app_mono h (le_refl x),
    fun h => le_of_app_le fun x => by rw [comp_apply,comp_apply]; exact h x⟩

def orbit (d x : Completion) := Set.range (run d x)

theorem observes (d x : Completion) : Observes (orbit d x) (test d x) := by
  intro f g
  rw [test_le,orbit,Set.forall_mem_range]

/-- A map commuting with each generator commutes with every finite experiment. -/
theorem transport (i : ∀ a z, r •ₐ (d •ₐ a •ₐ z) = e •ₐ a •ₐ (r •ₐ z)) (x : Completion)
    (l : List Completion) : r •ₐ run d x l = run e (r •ₐ x) l := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => rw [run,run,ih,i]

theorem fusion (i : ∀ a z, r •ₐ (d •ₐ a •ₐ z) = e •ₐ a •ₐ (r •ₐ z)) (x : Completion) :
    test d x ○ (C •ₐ B •ₐ r) = test e (r •ₐ x) := by
  apply ext_app
  intro f
  rw [comp_apply,pre,test_eq]
  intro l
  rw [comp_apply,transport i]

theorem induction (i : ∀ a z, r •ₐ (d •ₐ a •ₐ z) = d •ₐ a •ₐ (r •ₐ z))
    (h : r •ₐ x = x) : test d x •ₐ r = test d x •ₐ I := by
  rw [test_eq]
  intro l
  rw [transport i,h,identity_apply]

end Hstar.Observation.Completion.TraceTest
