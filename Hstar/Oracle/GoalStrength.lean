module

public import Hstar.Oracle.Representation
import Hstar.Oracle.QLessPredicates
public import Hstar.Oracle.GoalCode
import Hstar.Oracle.GoalStage

/-! # Exact strength of a universal subgoal evaluator -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.GoalCode

open Hstar.ClosedLambda Hstar.EffectiveHierarchy Hstar.QLess
open Hstar.PartrecCompiler (encodeTerm num primrec_encodeNum)

variable (d : GoalCode)

theorem covariant :
    d.W = covariantSup (embed (bind d.transition)) (embed (Algebra.denote .identity)) :=
  (covariantSup_identity _).symm

theorem answers (p : ℕ → Prop) : Answers d.W p ↔ Coanalytic p := by
  classical
  constructor
  · rw [covariant]
    exact Answers.coanalytic
  · intro h
    obtain ⟨edge, root, hedge, hroot, ha⟩ := h.has_computable_accessibility
    obtain ⟨e, he⟩ := Trees.exists_computesChild hedge.to_comp
    have ht : Primrec fun n => encodeTerm (d.goal e (root n)) :=
      primrec_appIndex.comp (Primrec.const (encodeTerm (Quoting.fixTerm (d.family e))))
        (primrec_encodeNum.comp hroot)
    obtain ⟨a, ha'⟩ := Trees.realizes_nat ht.to_comp
    let f := lam2 (cst Reach.lookup ⋆ (cst a ⋆ v1) ⋆ (cst d.tag ⋆ v0))
    refine ⟨f, fun n => ?_⟩
    have hf : Behavior.app f (num n) = d.probe (encodeTerm (d.goal e (root n))) := by
      apply Behavior.ext
      intro x
      rw [probe, Behavior.comp_apply, ← ha']
      unfold f
      beta
    rw [hf, readout, ← program, accessible _ he, ← ha]

theorem boolean (p : ℕ → Prop) : (∃ t, Decides d.W t p) ↔ Hyperarithmetical p := by
  constructor
  · rw [covariant]
    exact fun ⟨_, h⟩ => h.hyper
  · exact fun h => decide_of_answers ((d.answers _).mpr h.1) ((d.answers _).mpr h.2)

theorem universal : Universal d.W := by
  intro x
  refine ⟨?_, fun h => h.relative fun p => (d.answers p).mpr⟩
  rw [covariant]
  exact diagram_covariant _ _

end Hstar.Observation.Completion.GoalCode
