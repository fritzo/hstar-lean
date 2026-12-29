module

public import Hstar.A.CompletedPairs
public import Hstar.BasicTypes
import Hstar.Oracle.BinderResidual

/-! # Source-theory bridge for the right adjoint of `A`

Exposes `FFAIL` and its three adjunction laws in the exact
`Completion.app` / `Completion.comp` / `Behavior.aConstructor` shape emitted
by Pomagma's Lean verifier for `a.theory`.
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.CompletedBinderResidual

open Hstar.Observation Hstar.Observation.Behavior
open Hstar.Observation.Completion

def FFAIL : Completion :=
  Completion.comp
    (Completion.app (Completion.embed (Algebra.denote .b : Behavior))
      (Completion.comp (Completion.embed (Algebra.denote .leastFixedPoint : Behavior))
        (Completion.embed rawSemi)))
    (Completion.embed (Algebra.denote .b : Behavior))

private theorem ffail_eq_failure : FFAIL = Kernel.failure := rfl

theorem ffail_def :
    FFAIL = Completion.comp
      (Completion.app (Completion.embed (Algebra.denote .b : Behavior))
        (Completion.comp (Completion.embed (Algebra.denote .leastFixedPoint : Behavior))
          (Completion.embed rawSemi)))
      (Completion.embed (Algebra.denote .b : Behavior)) :=
  rfl

theorem app_a_ffail :
    Completion.app (Completion.embed aConstructor) FFAIL =
      Completion.embed (Bot.bot : Behavior) := by
  rw [ffail_eq_failure]
  exact (Kernel.pair_zero Kernel.failure).mpr le_rfl

theorem le_ffail_join_kk_a (q : Completion) :
    q ≤ FFAIL ⊔ Completion.app (Completion.embed (Algebra.denote .k : Behavior))
      (Completion.app (Completion.embed (Algebra.denote .k : Behavior))
        (Completion.app (Completion.embed aConstructor) q)) := by
  rw [ffail_eq_failure]
  exact (Kernel.pair_residual q (Completion.app (Completion.embed aConstructor) q)).mp le_rfl

theorem le_ffail_of_app_a_eq_bot (q : Completion)
    (h : Completion.app (Completion.embed aConstructor) q =
      Completion.embed (Bot.bot : Behavior)) :
    q ≤ FFAIL := by
  rw [ffail_eq_failure]
  exact (Kernel.pair_zero q).mp h

end Hstar.Pomagma.CompletedBinderResidual
