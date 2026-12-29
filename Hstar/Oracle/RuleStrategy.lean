module

public import Hstar.Oracle.RuleInduction
import Hstar.Oracle.ModalExamples
import Hstar.Oracle.CompletedOrder
import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-! # A strategy for choosing a successful rule

A single routing program selects rules for goals. The normalized product
with the conclusions must cover the identity. The product with the
premises must admit total induction. Existence in the completion follows
by choosing a rule at the first stage where the goal is generated.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Kernel
open OrdinalApprox
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)

variable {a b l p : Completion} {B : ℕ → ℕ → Prop}

theorem strategy_closed (cover : step I ≤ step (product l b)) {X : Set ℕ}
    (hx : X ∈ solutions (step b) (step a)) : operator (product l a) X ⊆ X := by
  have h := (step_order _ _).mp cover X
  rw [operator_product] at h
  have id : operator I X = X := by
    change extent (app I (reprSet X)) = _
    rw [identity_apply, extent_repr]
  rw [id] at h
  change app (step b) (reprSet X) ≤ app (step a) (reprSet X) at hx
  rw [step_at, step_at, extent_repr, repr_order] at hx
  rw [operator_product]
  exact Set.Subset.trans ((operator l).monotone hx) h

theorem Generates.fire (d : Generates a b p) (cover : step I ≤ step (product l b)) :
    Generates a b (app (step (product l a)) p) := by
  rw [generates_iff, step_at, extent_repr]
  exact fun X hx => Set.Subset.trans ((operator _).monotone ((generates_iff _ _ _).mp d X hx))
    (strategy_closed cover hx)

theorem Generates.of_strategy (t : Total (product l a)) (cover : step I ≤ step (product l b)) :
    Generates a b BOT := by
  apply (generates_iff _ _ _).mpr
  intro X hx
  have h := (operator _).lfp_le (strategy_closed cover hx)
  rw [show (operator (product l a)).lfp = Set.univ from t] at h
  exact Set.Subset.trans (Set.subset_univ _) h

private theorem stage_induction (F : Set ℕ →o Set ℕ) (X : Set ℕ)
    (step : ∀ i : Ordinal.{0}, lfpApprox F ⊥ i ⊆ X → F (lfpApprox F ⊥ i) ⊆ X) :
    F.lfp ⊆ X := by
  obtain ⟨i,hi⟩ := lfp_mem_range_lfpApprox F
  rw [← hi]
  clear hi
  induction i using Ordinal.limitRecOn with
  | zero =>
    rw [lfpApprox_zero]
    exact _root_.bot_le
  | add_one i ih =>
    rw [lfpApprox_add_one F (x := ⊥) _root_.bot_le]
    exact step i ih
  | limit i li ih =>
    rw [lfpApprox_of_isSuccLimit F li]
    exact iSup_le fun j => ih j j.property

private theorem choose_rule (a : Completion) (h : (infer a B).lfp = Set.univ) (j : ℕ) :
    ∃ i, B i j ∧ ∀ t : Ordinal.{0}, j ∈ infer a B (lfpApprox (infer a B) ⊥ t) →
      i ∈ operator a (lfpApprox (infer a B) ⊥ t) := by
  let F := infer a B
  let T := {t : Ordinal.{0} | j ∈ F (lfpApprox F ⊥ t)}
  have ne : T.Nonempty := by
    obtain ⟨i,hi⟩ := lfp_mem_range_lfpApprox F
    refine ⟨i,?_⟩
    change j ∈ F (lfpApprox F ⊥ i)
    rw [hi, F.map_lfp]
    exact show j ∈ (infer a B).lfp by rw [h]; trivial
  obtain ⟨t,ht,minimal⟩ := wellFounded_lt.has_min T ne
  obtain ⟨i,hi,e⟩ := ht
  refine ⟨i,e,fun u hu => ?_⟩
  have le : t ≤ u := le_of_not_gt (minimal u hu)
  exact (operator a).monotone (lfpApprox_mono_right F le) hi

theorem Box.strategy (hb : Box b B) :
    Generates a b BOT ↔ ∃ l, step I ≤ step (product l b) ∧ Total (product l a) := by
  refine ⟨?_,by rintro ⟨l,c,t⟩; exact .of_strategy t c⟩
  intro d
  have h : (infer a B).lfp = Set.univ :=
    Set.eq_univ_of_forall fun _ => (hb.generates _ _).mp d (bot_apply _)
  choose r hr using choose_rule a h
  obtain ⟨l,hl⟩ := exists_box (fun j i => i = r j)
  refine ⟨l,((box_identity.order (hl.mul hb)).mpr ?_),?_⟩
  · rintro j _ rfl
    exact ⟨r j,rfl,(hr j).1⟩
  let X := (operator (product l a)).lfp
  have inc : (infer a B).lfp ⊆ X := by
    apply stage_induction
    intro t it j hj
    apply (operator (product l a)).map_lfp.le
    change j ∈ operator (product l a) X
    rw [operator_product]
    apply (hl _ _).mpr
    rintro _ rfl
    exact (operator a).monotone it ((hr j).2 t hj)
  rw [h] at inc
  exact Set.univ_subset_iff.mp inc

end Hstar.Observation.Completion.Kernel
