module

public import Hstar.Cut.NormalTrees
public import Hstar.Adaptive.Masks
import Hstar.Pair.Approximation
import Hstar.Semi

/-!
# Arbitrarily ranked normalizable masks for finite normal pairs

The mask is synthesized adaptively from the finite source certificates.
No admissibility assumption enters normalization. A total Boolean test
then decides admissibility of the synthesized masked pair.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

theorem CutProgram.closed_rename_subst {n m : Nat} (t : CutProgram 0)
    (ρ : Fin 0 → Fin n) (σ : Fin n → CutProgram m) :
    (t.rename ρ).subst σ = t.rename Fin.elim0 := by
  rw [subst_rename, ← subst_vars]
  congr 1
  funext i
  exact Fin.elim0 i

theorem CutProgram.denote_closed_rename {n : Nat} (t : CutProgram 0)
    (env : Fin n → Behavior) : (t.rename Fin.elim0).denote env = t.denote Fin.elim0 := by
  rw [denote_rename]
  congr 1
  funext i
  exact Fin.elim0 i

structure InterposedMaskResult (depth : Nat) (r s : CutProgram 0) where
  chain : List EtaProjection
  ranked : MaskChain.Ranked depth chain
  certificate : CutNormalization
    (.app (r.rename Fin.elim0)
      (CutProgram.chain chain (.app (s.rename Fin.elim0) (.var 0) : CutProgram 1))) []

def adaptiveInterposed (depth : Nat) (r s : CutProgram 0)
    (hr : CutNormalization r []) (hs : CutNormalization s []) : InterposedMaskResult depth r s := by
  let sec : CutProgram 1 := .app (s.rename Fin.elim0) (.var 0)
  have hc : CutNormalization sec [] := .app (hs.applyVar 1 Fin.elim0 0)
  let ρ : Fin 1 → Option (Fin 1) := fun _ => none
  let answer := (adaptiveMaskSolvers depth).substitution.solve
    (hr.applyVar 1 Fin.elim0 0) 0 ρ sec hc
  refine ⟨answer.chain, answer.ranked, .app ?_⟩
  have hh := answer.certificate
  rw [CutProgram.closed_rename_subst] at hh
  simpa only [List.map_nil, List.nil_append, List.map_cons, CutProgram.subst,
    CutProgram.headSubst, ρ] using hh

def InterposedMaskResult.projection {depth : Nat} {r s : CutProgram 0}
    (a : InterposedMaskResult depth r s) : EtaProjection := MaskChain.projection a.chain

def InterposedMaskResult.normal {depth : Nat} {r s : CutProgram 0}
    (a : InterposedMaskResult depth r s) : Bohm 1 := a.certificate.normalize.tree

theorem InterposedMaskResult.denote_normal {depth : Nat} {r s : CutProgram 0}
    (a : InterposedMaskResult depth r s) (env : Fin 1 → Behavior) :
    a.normal.denote env = Observation.Behavior.app (r.denote Fin.elim0)
      (Observation.Behavior.app a.projection.denote
        (Observation.Behavior.app (s.denote Fin.elim0) (env 0))) := by
  have h := a.certificate.normalize.correct env
  change a.normal.denote env = (CutProgram.app _ _).denote env at h
  rw [CutProgram.denote_app, CutProgram.denote_closed_rename, CutProgram.denote_chain,
    CutProgram.denote_app, CutProgram.denote_closed_rename] at h
  exact h

def InterposedMaskResult.pairMask {depth : Nat} {r s : CutProgram 0}
    (a : InterposedMaskResult depth r s) : EtaProjection := .arrow a.projection a.projection

theorem InterposedMaskResult.pairMask_rank {depth : Nat} {r s : CutProgram 0}
    (a : InterposedMaskResult depth r s) :
    Observation.Behavior.MaskRank (depth + 1) a.pairMask.denote :=
  .arrow (MaskChain.rank_projection a.ranked) (MaskChain.rank_projection a.ranked)

def InterposedMaskResult.compositeNormal {depth : Nat} {r s : CutProgram 0}
    (a : InterposedMaskResult depth r s) : Bohm 0 :=
  .lam (a.projection.normalizer.cut (a.projection.normalizer.maskVar 0 a.normal))

theorem InterposedMaskResult.denote_compositeNormal {depth : Nat} {r s : CutProgram 0}
    (a : InterposedMaskResult depth r s) : a.compositeNormal.denote Fin.elim0 =
      Algebra.comp
        (Observation.Behavior.app a.pairMask.denote (r.denote Fin.elim0))
        (Observation.Behavior.app a.pairMask.denote (s.denote Fin.elim0)) := by
  apply Observation.Behavior.ext
  intro x
  rw [InterposedMaskResult.compositeNormal, Bohm.denote_lam_apply,
    a.projection.normalizer.cut_correct, ProjectionNormalizer.maskVar_correct, a.denote_normal]
  simp only [Function.update_self, Fin.cases_zero]
  rw [Observation.Behavior.comp_apply, InterposedMaskResult.pairMask, EtaProjection.denote,
    Observation.Behavior.projectionArrow_apply, Observation.Behavior.projectionArrow_apply]
  have hi (z : Behavior) : Observation.Behavior.app a.projection.denote
      (Observation.Behavior.app a.projection.denote z) = Observation.Behavior.app a.projection.denote z := by
    simpa only [Observation.Behavior.comp_apply] using
      congrArg (fun f : Behavior => Observation.Behavior.app f z)
        (Observation.Behavior.EtaProjection_idempotent a.projection)
  rw [hi]

/-- All data in the mask and the complete finite normal result are computed
from source trees and requested rank. -/
def normalPairMask (depth : Nat) (r s : Bohm 0) : InterposedMaskResult depth r.toCut s.toCut :=
  adaptiveInterposed depth r.toCut s.toCut r.cutNormalization s.cutNormalization

def adaptivePairAdmissible (depth : Nat) (r s : Bohm 0) : Bool :=
  let normal := (normalPairMask depth r s).compositeNormal
  identityCompare normal.weight normal

theorem adaptivePairAdmissible_iff (depth : Nat) (r s : Bohm 0) :
    adaptivePairAdmissible depth r s = true ↔ Algebra.Admissible
      (Observation.Behavior.app (normalPairMask depth r s).pairMask.denote (r.denote Fin.elim0))
      (Observation.Behavior.app (normalPairMask depth r s).pairMask.denote (s.denote Fin.elim0)) := by
  rw [adaptivePairAdmissible, Observation.Behavior.identityCompare_iff _ _ le_rfl,
    InterposedMaskResult.denote_compositeNormal, Bohm.denote_toCut, Bohm.denote_toCut]
  rfl

theorem adaptivePairAdmissible_of_admissible (depth : Nat) (r s : Bohm 0)
    (h : Algebra.Admissible (r.denote Fin.elim0) (s.denote Fin.elim0)) :
    adaptivePairAdmissible depth r s = true := by
  apply (adaptivePairAdmissible_iff depth r s).mpr
  apply Algebra.admissible_mono h
  · simpa only [Observation.Behavior.identity_apply] using
      Observation.Behavior.app_mono (Observation.Behavior.EtaProjection_le_identity _)
        (le_rfl : r.denote Fin.elim0 ≤ _)
  · simpa only [Observation.Behavior.identity_apply] using
      Observation.Behavior.app_mono (Observation.Behavior.EtaProjection_le_identity _)
        (le_rfl : s.denote Fin.elim0 ≤ _)

end Hstar
