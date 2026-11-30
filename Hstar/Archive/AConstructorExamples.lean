module

public import Hstar.A.BindBoxes
public import Hstar.A.ConstructorProgram
import Hstar.StrictPairCompleteness

/-! The two callbacks that require tests are visible at finite unfoldings. -/

@[expose] public section

set_option maxRecDepth 5000

namespace Hstar.AConstructor

open Observation (Behavior)
open Observation.Behavior
open ABindFieldBoxes
open GenericABind (packed_stack_ne_bot pack_stack fieldSelectorAt_apply)

def stage (k : Nat) : Behavior := unfold (Algebra.denote operatorTerm) k

theorem pair_le_stage (k n : Nat) : Algebra.pair (retract (stage k) n) (pack n) ≤ stage (k + 1) := by
  have h : stage (k + 1) = widths (stage k) := operatorTerm_apply _
  rw [h]
  exact (widths_le_iff _ _).mp le_rfl n

theorem boxFamilyTest_stage_one : app (stage 1) (Algebra.denote .boxFamilyTest) = ⊤ := by
  apply _root_.le_top.antisymm
  have h := app_mono (pair_le_stage 0 1) (le_rfl : (Algebra.denote .boxFamilyTest : Behavior) ≤ _)
  rw [Behavior.pair_apply, boxFamilyTest_apply] at h
  apply le_trans ?_ h
  let x := app (Algebra.denote .k) (app (pack 1) (⊤ : Behavior))
  have ht : app (arityTest 1) x = ⊤ := by
    rw [arityTest_apply]
    change app div (app (app x ⊤) ⊥) = _
    dsimp only [x]
    rw [Behavior.k_apply]
    apply div_eq_top_of_ne_bot
    exact packed_stack_ne_bot 1 ⊤ [⊥] (by simp)
  have hr : arityTest 1 ≤ retract (stage 0) 1 := test_le_retraction List.mem_cons_self
  calc
    ⊤ = app (app (arityTest 1) x) ⊥ := by rw [ht, top_apply]
    _ ≤ _ := app_mono (app_mono hr le_rfl) le_rfl

theorem forgedFieldCallback_stage_two :
    app (stage 2) (Algebra.denote forgedFieldCallback) = ⊤ := by
  apply _root_.le_top.antisymm
  have h := app_mono (pair_le_stage 1 1) (le_rfl : (Algebra.denote forgedFieldCallback : Behavior) ≤ _)
  rw [Behavior.pair_apply, forgedFieldCallback_apply] at h
  apply le_trans ?_ h
  let s := pack 1
  let r := retract (stage 0) 0
  let t := forwardTest (stage 1) 1 0
  let x := app (Algebra.denote .k) (app (app s ⊥) (app s s))
  have htest : t ≤ retract (stage 1) 1 :=
    test_le_retraction (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨0, rfl⟩))
  refine le_trans ?_ (app_mono htest (le_rfl : x ≤ x))
  dsimp only [t]
  rw [forwardTest, forward_apply]
  have hpair := app_mono (pair_le_stage 0 0) (le_rfl : callback (feed 1 0) (project 1 0) x ≤ _)
  rw [Behavior.pair_apply, callback_apply, feed_apply, project_apply] at hpair
  apply le_trans ?_ hpair
  have hfield : fields (0 : Fin 1) (app (pack 0) ⊥) = [app (pack 0) ⊥] := rfl
  rw [hfield, applyList]
  change ⊤ ≤ app (app x _) _
  rw [show app x (app (pack 0) ⊥) = app (app s ⊥) (app s s) from Behavior.k_apply _ _]
  let k := GenericABind.fieldSelectorAt 1 0 r
  change ⊤ ≤ app (app (app (pack 1) ⊥) (app s s)) k
  have he := pack_stack 1 (⊥ : Behavior) k [app s s] [] rfl
  change app (app (app (pack 1) ⊥) (app s s)) k = applyList (app k ⊥) [app s s] at he
  rw [he]
  change ⊤ ≤ applyList (app (GenericABind.fieldSelectorAt 1 0 r) ⊥) [app s s]
  rw [fieldSelectorAt_apply 1 0 r ⊥ [app s s] rfl (app s s) rfl]
  have ha : arityTest 0 ≤ r := test_le_retraction List.mem_cons_self
  refine le_trans ?_ (app_mono ha (le_rfl : app s s ≤ app s s))
  rw [arityTest_apply]
  apply le_of_eq
  symm
  apply div_eq_top_of_ne_bot
  exact packed_stack_ne_bot 1 s [⊥] (by simp)

end Hstar.AConstructor

namespace Hstar.ABindFieldBoxes

open Observation (Behavior)
open Observation.Behavior

/-- The finite forwarding observation is also an observation of A. -/
theorem forgedFieldCallback_top : app aConstructor (Algebra.denote forgedFieldCallback) = ⊤ := by
  have hflat : AConstructor.stage 2 ≤ Algebra.denote AConstructor.term := by
    rw [AConstructor.stage]
    change unfold (Algebra.denote AConstructor.operatorTerm) 2 ≤
      app (Algebra.denote .leastFixedPoint) (Algebra.denote AConstructor.operatorTerm)
    rw [leastFixedPoint_apply]
    exact unfold_le_fixed _ _
  have heq : (Algebra.denote AConstructor.term : Behavior) = aConstructor := by
    rw [aConstructor]
    apply le_antisymm <;> apply (Observation.Completion.embed_le_iff _ _).mp <;>
      rw [AConstructor.term_eq_A, Observation.Completion.aConstructor_eq_A]
  have h : AConstructor.stage 2 ≤ aConstructor := heq ▸ hflat
  exact _root_.le_top.antisymm (AConstructor.forgedFieldCallback_stage_two ▸ app_mono h le_rfl)

end Hstar.ABindFieldBoxes
