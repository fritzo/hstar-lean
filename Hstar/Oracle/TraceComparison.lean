module

public import Hstar.Oracle.TraceTest
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedInduction

/-! # Exact comparison of machines by arbitrary finite experiments -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.TraceTest
local infixl:70 " •ₐ " => app
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)
variable {d e f g x y z w a b r : Completion}

/-- Feed letters in list order. Each action acts on a shared state. -/
def run (d x : Completion) : List Completion → Completion
  | [] => x
  | a :: l => run d (d •ₐ a •ₐ x) l

theorem pair_le : pair x y ≤ pair z w ↔ x ≤ z ∧ y ≤ w := by
  constructor
  · intro h
    have i := app_mono h (le_refl K)
    have j := app_mono h (le_refl (K •ₐ I))
    simp only [Horn.pair_at,k_apply,identity_apply] at i j
    exact ⟨i,j⟩
  exact fun h => app_mono (app_mono le_rfl h.1) h.2

theorem step :
    record d f •ₐ x ≤ record e g •ₐ y ↔
    f •ₐ x ≤ g •ₐ y ∧ ∀ a, record d f •ₐ (d •ₐ a •ₐ x) ≤ record e g •ₐ (e •ₐ a •ₐ y) := by
  rw [unfold d,unfold e,pair_le]
  apply and_congr_right
  intro _
  exact ⟨fun h a => by simpa only [next] using app_mono h (le_refl a),
    fun h => le_of_app_le fun a => by rw [next,next]; exact h a⟩

/-- A simulation needs only the output bound and closure under matching letters. -/
theorem simulate {R : Completion → Completion → Prop} (seed : R x y)
    (out : ∀ u v, R u v → f •ₐ u ≤ g •ₐ v)
    (move : ∀ u v, R u v → ∀ a, R (d •ₐ a •ₐ u) (e •ₐ a •ₐ v)) :
    record d f •ₐ x ≤ record e g •ₐ y := by
  have apply_e (u t : Completion) : C •ₐ I •ₐ u •ₐ t = t •ₐ u := by
    rw [tran_apply,identity_apply]
  rw [record,← apply_e x]
  apply app_Y_le
  intro n
  rw [apply_e]
  induction n generalizing x y with
  | zero => rw [iter,bot_apply]; exact embed_bot_le _
  | succ n ih =>
    rw [iter,node_at,unfold e,pair_le]
    refine ⟨out x y seed,le_of_app_le fun a => ?_⟩
    rw [comp_apply,tran_apply,next]
    exact ih (move x y seed a)

theorem comparison :
    record d f •ₐ x ≤ record e g •ₐ y ↔ ∀ l, f •ₐ run d x l ≤ g •ₐ run e y l := by
  constructor
  · intro h l
    induction l generalizing x y with
    | nil => exact (step.mp h).1
    | cons a l ih => exact ih ((step.mp h).2 a)
  intro h
  exact simulate (R := fun u v => ∀ l, f •ₐ run d u l ≤ g •ₐ run e v l)
    h (fun _ _ i => i []) (fun _ _ i a l => i (a :: l))

theorem test_le :
    test d x •ₐ f ≤ test e y •ₐ g ↔ ∀ l, f •ₐ run d x l ≤ g •ₐ run e y l := by
  rw [test_at,test_at,comparison]

theorem test_eq :
    test d x •ₐ f = test e y •ₐ g ↔ ∀ l, f •ₐ run d x l = g •ₐ run e y l := by
  simp only [le_antisymm_iff,test_le,forall_and]

end Hstar.Observation.Completion.TraceTest
