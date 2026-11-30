module

public import Hstar.Cut.NeutralApplication

/-!
# Certificate interface for adaptive head masks

The base case uses one ignored argument for each supplied input. Its
source can be any program with a finite certificate, not just a normal
Böhm tree. Higher ranks will use fresh neutral application to avoid
substituting a merely semantic normal representative.
-/

@[expose] public section

namespace Hstar

structure HeadMaskResult (depth : Nat) {n : Nat} (f : CutProgram n) (args : List (CutProgram n)) where
  projection : EtaProjection
  rank : Observation.Behavior.MaskRank depth projection.denote
  certificate : CutNormalization (.cut projection f) args

structure HeadMaskSolver (depth : Nat) where
  solve : ∀ (m : Nat) (f : CutProgram (m + 1)) (args : List (CutProgram (m + 1))),
    CutNormalization f [] → CutNormalizations args → HeadMaskResult depth f args

def HeadMaskSolver.zero : HeadMaskSolver 0 where
  solve := fun m f args hf _ => by
    let zs : List (CutProgram (m + 1)) := List.replicate args.length (.cut .bot (.var 0))
    have hz : ∀ z ∈ zs, z.isZero = true := by
      intro z h
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
      rfl
    have hc : CutNormalization (f.apps zs) [] := CutNormalization.apps zs (by
      simpa only [List.nil_append, List.append_nil] using hf.appendZeros 0 args.length)
    refine ⟨.botMask args.length,
      .zero (Observation.Behavior.EtaProjection_le_identity _) (EtaProjection.botMask_top _), ?_⟩
    simpa only [zs, List.length_replicate] using CutNormalization.ignorePartial zs hz (args := args) hc (by simp [zs])

end Hstar
