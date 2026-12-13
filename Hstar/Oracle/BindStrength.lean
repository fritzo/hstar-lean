module
import Hstar.Oracle.Transfer

public import Hstar.Oracle.Profile
import Hstar.Oracle.QLessPredicates
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.HyperarithmeticalSupport
public import Hstar.Oracle.Bind
import Hstar.Oracle.WellFounded

/-! # One additive BOOX oracle for the lightface coanalytic predicates -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.ClosedLambda Hstar.EffectiveHierarchy Hstar.QLess
open Hstar.PartrecCompiler (num numTerm encodeTerm primrec_encodeNum denote_numTerm)

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => (Algebra.denote Term.k : Behavior)

open Classical in
/-- Exact I/BOT answers obtained with a pure family of consumers. -/
def Answers (w : Completion) (p : ℕ → Prop) :=
  ∃ h : Behavior, ∀ n, app w (embed (ap h (num n))) = if p n then I else BOT

private def chooseBool (a b : Behavior) := lam2
  (cst (Algebra.denote .j) ⋆ (v0 ⋆ (cst a ⋆ v1) ⋆ cst K) ⋆
    (v0 ⋆ (cst b ⋆ v1) ⋆ cst Behavior.falseSelector))

theorem decide_of_answers {w : Completion} {p : ℕ → Prop}
    (hp : Answers w p) (hn : Answers w (fun n => ¬ p n)) :
    ∃ t, Decides w t p := by
  classical
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hn
  refine ⟨termOf (chooseBool a b), fun n => ?_⟩
  have h : app (embed (ap (chooseBool a b) (num n))) w =
      app (app w (embed (ap a (num n)))) (embed K) ⊔
      app (app w (embed (ap b (num n)))) (embed Behavior.falseSelector) := by
    approximate_completion
    unfold chooseBool
    simp only [lam2_apply, Algebra.eval, eval_cst, Fin.cases_zero]
    rfl
  change app (embed (ap (Algebra.denote (termOf _)) (Algebra.denote (numTerm n)))) w = _
  rw [denote_termOf, denote_numTerm, h, ha, hb]
  by_cases ht : p n <;> simp only [ht, not_true_eq_false, not_false_eq_true, ite_true,
    ite_false, identity_apply, bot_apply]
  · exact sup_eq_left.mpr (embed_bot_le _)
  · exact sup_eq_right.mpr (embed_bot_le _)

theorem Answers.coanalytic {f g : Behavior} {p : ℕ → Prop}
    (hp : Answers (covariantSup (embed f) (embed g)) p) : Coanalytic p := by
  classical
  obtain ⟨a, ha⟩ := hp
  let t (n : ℕ) := Term.app .box (.app (termOf a) (numTerm n))
  have ht : Primrec fun n => encodeTerm (t n) := primrec_appIndex.comp (Primrec.const _)
    (primrec_appIndex.comp (Primrec.const _) primrec_encodeNum)
  refine (covariantSup_coanalytic f g ht (a := fun _ => []) (Primrec.const _)).congr fun n => ?_
  have h (w : Completion) : app (embed (Algebra.denote (t n))) w =
      app w (embed (ap a (num n))) := by
    change app (embed (Behavior.box (ap (Algebra.denote (termOf a)) (Algebra.denote (numTerm n))))) w = _
    rw [denote_termOf, denote_numTerm]
    approximate_completion
    exact Behavior.box_apply _ _
  rw [h, ha, List.map_nil]
  split
  next hn =>
    exact iff_of_true (by
      rw [mem_embed, Behavior.nil_mem_traces_iff, Behavior.identity_apply]
      exact Behavior.nil_mem_traces_top) hn
  next hn => simp [mem_embed, Behavior.traces_bot, hn]

theorem bind_complete :
    ∃ r : Behavior, Additive (embed (bind r)) ∧
      (∀ p : ℕ → Prop, Answers (wellFoundedPart r) p ↔ Coanalytic p) ∧
      (∀ p : ℕ → Prop, (∃ t, Decides (wellFoundedPart r) t p) ↔ Hyperarithmetical p) ∧
      ∀ b : Behavior, wellFoundedPart r ≠ embed b := by
  classical
  obtain ⟨edge, root, hedge, hroot, ha⟩ := tableIndex_coanalytic.has_computable_accessibility
  obtain ⟨e, he⟩ := Trees.exists_computesChild hedge.to_comp
  let r := Reach.transition e
  have hw : wellFoundedPart r = covariantSup (embed (bind r)) I := (covariantSup_identity _).symm
  have pos (p : ℕ → Prop) (hp : Coanalytic p) : Answers (wellFoundedPart r) p := by
    obtain ⟨f, hf, h⟩ := coanalytic_reduces_to_tableIndex hp
    obtain ⟨a, ha'⟩ := Trees.realizes_nat (hroot.comp hf).to_comp
    refine ⟨Algebra.comp Reach.lookup a, fun n => ?_⟩
    rw [Behavior.comp_apply, ha', Reach.readout he]
    simp only [← ha, h]
  refine ⟨r, bind_additive _, fun p => ⟨fun h => ?_, pos p⟩, fun p => ⟨?_, ?_⟩, ?_⟩
  · rw [hw] at h
    exact h.coanalytic
  · rintro ⟨t, ht⟩
    rw [hw] at ht
    exact ht.hyper
  · exact fun h => decide_of_answers (pos _ h.1) (pos _ h.2)
  · intro b hb
    have h := pos _ tableIndex_coanalytic
    rw [hb] at h
    obtain ⟨a, h⟩ := h
    have ht : Primrec fun n => encodeTerm (.app (termOf b) (.app (termOf a) (numTerm n))) :=
      primrec_appIndex.comp (Primrec.const _) (primrec_appIndex.comp (Primrec.const _) primrec_encodeNum)
    have har : Arithmetical fun _ n => n ∈ Trees.tableIndex := by
      apply (convergence_arith ht).congr
      intro x n
      rw [← PartrecCompiler.converges_iff_found, Behavior.converges_iff_ne_bot, ← Behavior.denote_eq]
      change ap (Algebra.denote (termOf b))
        (ap (Algebra.denote (termOf a)) (Algebra.denote (numTerm n))) ≠ ⊥ ↔ _
      rw [denote_termOf, denote_termOf, denote_numTerm]
      specialize h n
      rw [app_embed] at h
      split at h
      next hn => exact iff_of_true (by rw [embedding.injective h]; exact Hstar.Plotkin.idB_ne_bot) hn
      next hn => simp [embedding.injective h, hn]
    exact tableIndex_not_hyperarithmetical ⟨tableIndex_coanalytic,
      har.neg.allSequences.congr fun _ => by simp⟩

end Hstar.Observation.Completion
