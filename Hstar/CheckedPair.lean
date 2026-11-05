module

public import Hstar.TreeNormalizationCode
public import Hstar.AdaptiveDensity
public import Hstar.QuotedTermEvaluation
import Hstar.Semi

/-!
# A sound and covering finite certificate checker

Inputs contain closed programs, a projection chain, and an interposed
normalization certificate. Rank evidence is unnecessary for soundness.
Every adaptively generated pair has such an input. This is still a host
algorithm; its finite tree-program realization is a separate obligation.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

structure CheckedPair where
  retraction : CutProgram 0
  section_ : CutProgram 0
  chain : List EtaProjection
  certificate : CutNormalization
    (.app (retraction.rename Fin.elim0)
      (CutProgram.chain chain (.app (section_.rename Fin.elim0) (.var 0) : CutProgram 1))) []

namespace CheckedPair

def projection (c : CheckedPair) : EtaProjection := MaskChain.projection c.chain

def mask (c : CheckedPair) : EtaProjection := .arrow c.projection c.projection

def normal (c : CheckedPair) : Bohm 1 := c.certificate.normalize.tree

theorem denote_normal (c : CheckedPair) (env : Fin 1 → Behavior) :
    c.normal.denote env = Observation.Behavior.app (c.retraction.denote Fin.elim0)
      (Observation.Behavior.app c.projection.denote
        (Observation.Behavior.app (c.section_.denote Fin.elim0) (env 0))) := by
  have h := c.certificate.normalize.correct env
  change c.normal.denote env = (CutProgram.app _ _).denote env at h
  rw [CutProgram.denote_app, CutProgram.denote_closed_rename, CutProgram.denote_chain,
    CutProgram.denote_app, CutProgram.denote_closed_rename] at h
  exact h

def compositeNormal (c : CheckedPair) : Bohm 0 :=
  .lam (c.projection.normalizer.cut (c.projection.normalizer.maskVar 0 c.normal))

theorem denote_compositeNormal (c : CheckedPair) : c.compositeNormal.denote Fin.elim0 =
    Algebra.comp
      (Observation.Behavior.app c.mask.denote (c.retraction.denote Fin.elim0))
      (Observation.Behavior.app c.mask.denote (c.section_.denote Fin.elim0)) := by
  apply Observation.Behavior.ext
  intro x
  rw [compositeNormal, Bohm.denote_lam_apply, c.projection.normalizer.cut_correct,
    ProjectionNormalizer.maskVar_correct, c.denote_normal]
  simp only [Function.update_self, Fin.cases_zero]
  rw [Observation.Behavior.comp_apply, mask, EtaProjection.denote,
    Observation.Behavior.projectionArrow_apply, Observation.Behavior.projectionArrow_apply]
  have hi (z : Behavior) : Observation.Behavior.app c.projection.denote
      (Observation.Behavior.app c.projection.denote z) = Observation.Behavior.app c.projection.denote z := by
    simpa only [Observation.Behavior.comp_apply] using
      congrArg (fun f : Behavior => Observation.Behavior.app f z)
        (Observation.Behavior.EtaProjection_idempotent c.projection)
  rw [hi]

def admissible (c : CheckedPair) : Bool :=
  identityCompare c.compositeNormal.weight c.compositeNormal

theorem admissible_iff (c : CheckedPair) : c.admissible = true ↔ Algebra.Admissible
    (Observation.Behavior.app c.mask.denote (c.retraction.denote Fin.elim0))
    (Observation.Behavior.app c.mask.denote (c.section_.denote Fin.elim0)) := by
  rw [admissible, Observation.Behavior.identityCompare_iff _ _ le_rfl, c.denote_compositeNormal]
  rfl

def term (c : CheckedPair) : Term :=
  .app (.app .pair (.app c.mask.compile c.retraction.compile))
    (.app c.mask.compile c.section_.compile)

theorem denote_term (c : CheckedPair) : (Algebra.denote c.term : Behavior) = Algebra.pair
    (Observation.Behavior.app c.mask.denote (c.retraction.denote Fin.elim0))
    (Observation.Behavior.app c.mask.denote (c.section_.denote Fin.elim0)) := by
  change Algebra.pair
    (Observation.Behavior.app (Algebra.denote c.mask.compile) (Algebra.denote c.retraction.compile))
    (Observation.Behavior.app (Algebra.denote c.mask.compile) (Algebra.denote c.section_.compile)) = _
  rw [EtaProjection.denote_compile, CutProgram.denote_compile, CutProgram.denote_compile]

theorem term_le_A (c : CheckedPair) (h : c.admissible = true) :
    Observation.Completion.embed (Algebra.denote c.term) ≤ Observation.Completion.A := by
  rw [c.denote_term]
  exact le_sSup ⟨_, _, c.admissible_iff.mp h, rfl⟩

def ofAdaptive (depth : Nat) (r s : Bohm 0) : CheckedPair :=
  let a := normalPairMask depth r s
  ⟨r.toCut, s.toCut, a.chain, a.certificate⟩

theorem ofAdaptive_admissible (depth : Nat) (r s : Bohm 0) :
    (ofAdaptive depth r s).admissible = adaptivePairAdmissible depth r s := rfl

theorem denote_ofAdaptive (depth : Nat) (r s : Bohm 0) :
    (Algebra.denote (ofAdaptive depth r s).term : Behavior) = Algebra.denote (Term.adaptivePair depth r s) := by
  rw [denote_term, Observation.Behavior.denote_adaptivePair]
  simp only [ofAdaptive, mask, projection, InterposedMaskResult.pairMask,
    InterposedMaskResult.projection, Bohm.denote_toCut]

end CheckedPair

namespace TreeCode

def checkedPair (c : CheckedPair) : QuotedTree :=
  .node (program c.retraction) (.node (program c.section_)
    (.node (list projection c.chain) (normalization c.certificate)))

def getCheckedPair : QuotedTree → Option CheckedPair
  | .node r (.node s (.node ps h)) => do
    let r ← getProgram 0 r
    let s ← getProgram 0 s
    let ps ← getList getProjection ps
    let h ← getNormalization
      (.app (r.rename Fin.elim0)
        (CutProgram.chain ps (.app (s.rename Fin.elim0) (.var 0) : CutProgram 1))) [] h
    return ⟨r, s, ps, h⟩
  | _ => none

theorem getCheckedPair_checkedPair (c : CheckedPair) : getCheckedPair (checkedPair c) = some c := by
  cases c with
  | mk r s ps h =>
    simp only [checkedPair, getCheckedPair, getProgram_program,
      getList_list projection _ getProjection_projection, Option.bind_eq_bind, Option.bind_some,
      getNormalization_normalization]
    rfl

/-- Reject invalid codes and valid certificates whose masked pair fails
identity comparison. Both cases return the existing finite BOT term. -/
def checkedTerm (input : QuotedTree) : Term :=
  match getCheckedPair input with
  | none => .bottom
  | some c => if c.admissible then c.term else .bottom

def checkedTree (input : QuotedTree) : QuotedTree := (checkedTerm input).syntaxTree

theorem checkedTerm_le_A (input : QuotedTree) :
    Observation.Completion.embed (Algebra.denote (checkedTerm input)) ≤ Observation.Completion.A := by
  unfold checkedTerm
  split
  · rw [Observation.Behavior.denote_bottom]
    exact Observation.Completion.embed_bot_le _
  · split
    · exact CheckedPair.term_le_A _ (by assumption)
    · rw [Observation.Behavior.denote_bottom]
      exact Observation.Completion.embed_bot_le _

theorem checkedTerm_covers (depth : Nat) (r s : Bohm 0) (h : adaptivePairAdmissible depth r s = true) :
    (Algebra.denote (checkedTerm (checkedPair (.ofAdaptive depth r s))) : Behavior) =
      Algebra.denote (Term.adaptivePair depth r s) := by
  simp only [checkedTerm, getCheckedPair_checkedPair, CheckedPair.ofAdaptive_admissible, h, ↓reduceIte]
  exact CheckedPair.denote_ofAdaptive depth r s

end TreeCode

namespace Observation.Completion

theorem A_eq_sSup_checkedTrees :
    A = sSup {c | ∃ input : QuotedTree, c = embed (Algebra.denote (TreeCode.checkedTerm input))} := by
  apply le_antisymm
  · rw [A_eq_sSup_adaptivePairs]
    apply sSup_le
    rintro _ ⟨depth, r, s, h, rfl⟩
    rw [← TreeCode.checkedTerm_covers depth r s h]
    exact le_sSup ⟨_, rfl⟩
  · apply sSup_le
    rintro _ ⟨input, rfl⟩
    exact TreeCode.checkedTerm_le_A input

end Observation.Completion
end Hstar
