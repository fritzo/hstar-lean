module

public import Hstar.Adaptive.Substitution

/-!
# Constructing normalizing masks at every finite rank

At each rank the substitution construction follows the source certificate.
The head construction at the next rank calls the previous rank on a fresh
neutral application. Shared projection chains retain every earlier subtree
certificate through explicit refinement.
-/

@[expose] public section

namespace Hstar

def HeadMaskSolver.succ {depth : Nat} (previous : HeadMaskSolver depth)
    (substitution : SubMaskSolver depth) : HeadMaskSolver (depth + 1) where
  solve := fun m f args hf ha => by
    cases args with
    | nil =>
      exact ⟨.identity, Observation.Behavior.MaskRank.identity _,
        .project hf (.mask .identity (CutDecoration.refl f)) .nil⟩
    | cons x xs =>
      cases ha with
      | cons hx hxs =>
        let ρ : Fin (m + 2) → Option (Fin (m + 1)) := Fin.cases none some
        let result := substitution.solve (hf.applyVar (m + 2) Fin.succ 0) m ρ x hx
        let σ := CutProgram.headSubst ρ (CutProgram.chain result.chain x)
        have he : (f.rename Fin.succ).subst σ = f := by
          rw [CutProgram.subst_rename]
          change f.subst (fun i => .var i) = f
          exact (CutProgram.subst_vars f id).trans (CutProgram.rename_id f)
        have hc := result.certificate
        rw [he] at hc
        have hg : CutNormalization (.app f (CutProgram.chain result.chain x)) [] := .app (by
          simpa only [List.map_nil, List.nil_append, List.map_cons, CutProgram.subst,
            CutProgram.headSubst, ρ, Fin.cases_zero] using hc)
        let answer := previous.solve m (.app f (CutProgram.chain result.chain x)) xs hg hxs
        exact ⟨.arrow (MaskChain.projection result.chain) answer.projection,
          .arrow (MaskChain.rank_projection result.ranked) answer.rank,
          .arrowApply result.chain answer.projection answer.certificate⟩

structure AdaptiveMaskSolvers (depth : Nat) where
  head : HeadMaskSolver depth
  substitution : SubMaskSolver depth

/-- A total finite-data construction at every requested rank. -/
def adaptiveMaskSolvers : (depth : Nat) → AdaptiveMaskSolvers depth
  | 0 => ⟨HeadMaskSolver.zero, SubMaskSolver.ofHead HeadMaskSolver.zero⟩
  | depth + 1 =>
    let previous := adaptiveMaskSolvers depth
    let head := previous.head.succ previous.substitution
    ⟨head, SubMaskSolver.ofHead head⟩

end Hstar
