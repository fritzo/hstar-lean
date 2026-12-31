module

public import Hstar.A.CompletedPairs
import Hstar.Bohm.Cover
import Hstar.Oracle.ArgumentTree
import Hstar.Oracle.BinderResidual
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # A partial left adjoint to evaluation from the pair binder

The section of evaluation below its greatest possible output has a
program left adjoint. The domain test is one inequality on constants.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Dependent
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "SEMI" => embed Behavior.rawSemi
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => comp
local notation "B" => embed (Algebra.denote Term.b)
local notation "C" => embed (Algebra.denote Term.c)
local notation "J" => embed (Algebra.denote Term.j)
local notation "D" => embed Behavior.div
local notation "V" => embed (Algebra.denote Term.closure)
namespace Domain
variable {f g h k x y p q c d r t u v : Completion}
local notation "P" => embed (Algebra.denote Term.intersection)
local notation "L" => C ⋅ B
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "A" => embed (Algebra.denote Term.aConstructor)
local notation "E" => C ⋅ I

def extract := A ◆ L

theorem extract_le : extract ⋅ h ≤ x ↔ ∀ r s, r ◆ s ≤ I → r ⋅ (h ⋅ s) ≤ x := by
  rw [extract,comp_apply,Kernel.admissible_le]
  simp only [tran_apply]
  change (∀ r s, r ◆ s ≤ I → (r ◆ h) ⋅ s ≤ x) ↔ _
  simp only [comp_apply]

theorem evaluate_at (x p : Completion) : E ⋅ x ⋅ p = p ⋅ x := by
  rw [tran_apply,identity_apply]

open Behavior.Argument (Fits Force tree)

private theorem fits_approx {v : Behavior} (d : embed v ≤ h) (a : h ◆ K ≤ I) : Fits v := by
  intro y
  have i := app_mono a (le_refl (embed y))
  rw [comp_apply,identity_apply] at i
  exact (embed_le_iff ..).mp ((embed_app_le d (embed_app_le le_rfl le_rfl)).trans i)

private theorem force_approx {v : Behavior} (d : embed v ≤ h) (a : extract ⋅ h ≤ x) :
    Force v x := by
  intro r s e
  have k : embed r ◆ embed s ≤ I := by
    apply le_of_app_le
    intro z
    rw [comp_apply,identity_apply]
    approximate_completion
    exact e _
  exact (embed_app_le le_rfl (embed_app_le d le_rfl)).trans (extract_le.mp a _ _ k)

private theorem finite (a : h ◆ K ≤ I) (b : extract ⋅ h ≤ x)
    {v : Behavior} (e : embed v ≤ h) (p : Behavior) :
    embed (Behavior.app v p) ≤ embed p ⋅ x := by
  obtain ⟨w,rfl⟩ := Behavior.ofCode_surjective v
  obtain ⟨z,rfl⟩ := Behavior.ofCode_surjective p
  intro args k
  obtain ⟨r,m,l⟩ := bohm_head_cover w (z :: args)
    ((Behavior.mem_traces_app (Behavior.ofCode w) z args).mp k)
  apply tree (fits_approx e a) (force_approx e b) r m (Behavior.ofCode z)
  rw [← code_compile_bohm]
  exact (Behavior.mem_traces_app (Behavior.ofCode (.ofTerm r.compile)) z args).mpr l

theorem evaluation : h ≤ E ⋅ x ↔ h ◆ K ≤ I ∧ extract ⋅ h ≤ x := by
  constructor
  · intro a
    constructor
    · apply le_of_app_le
      intro y
      rw [comp_apply,identity_apply]
      exact (app_mono a le_rfl).trans_eq ((evaluate_at ..).trans (k_apply ..))
    apply extract_le.mpr
    intro r s i
    have e := app_mono i (le_refl x)
    rw [comp_apply,identity_apply] at e
    exact (app_mono le_rfl ((app_mono a le_rfl).trans_eq (evaluate_at ..))).trans e
  rintro ⟨a,b⟩
  apply le_of_app_le
  intro p
  rw [evaluate_at]
  refine iSup_le fun v => iSup_le fun w => ?_
  exact (finite a b v.property w.val).trans (app_mono w.property le_rfl)

theorem decode (x : Completion) : extract ⋅ (E ⋅ x) = x := by
  refine le_antisymm (evaluation.mp le_rfl).2 ?_
  have i : I ◆ I ≤ I := by apply le_of_app_le; intro y; rw [comp_apply,identity_apply]
  have e := extract_le.mp (le_refl (extract ⋅ (E ⋅ x))) I I i
  rwa [identity_apply,evaluate_at,identity_apply] at e

theorem fits : h ◆ K ≤ I ↔ h ≤ E ⋅ TOP :=
  (and_iff_left (le_embed_top _)).symm.trans evaluation.symm

end Domain
end Dependent
end Hstar.Observation.Completion
