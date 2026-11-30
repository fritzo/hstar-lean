module

public import Hstar.GenericABind.Denote
public import Hstar.BasicTypes
import Hstar.GenericABind.Approximation
import Hstar.Semi

/-! A finite structural defect witnesses a concrete SEMI rejection under
one exact assignment of all live pairs. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior

theorem BadForward.concrete_semi_top {a last : Nat} {t : Expr 1} (ht : LiveAt a t)
    (h : BadForward (a + 1) (t.beta (.atom (.rigid a))) a last) :
    ∃ atoms : Atom → Behavior,
      (∀ i, Algebra.comp (atoms (.retract i)) (atoms (.sec i)) = Algebra.denote .identity) ∧
      app (app rawSemi ((.lam t : Expr 0).evalClosed atoms)) ⊥ = ⊤ := by
  have hlive := (ht.weaken (Nat.le_succ a)).beta (.atom (.rigid a) (Nat.lt_succ_self _))
  obtain ⟨budget, tests, d, hs, hbot, htop⟩ :=
    h.exact_discriminator (fun _ _ h => pair_le_aConstructor h) hlive (Nat.lt_succ_self _)
  let v := fun i => i == a
  let atoms := atomValue budget (tests.realize budget) v
  let f := (.lam t : Expr 0).evalClosed atoms
  have hnot : ¬ f ≤ Algebra.denote .identity := by
    intro hle
    let marker := rigidValue budget v a
    have hbound := app_mono hle (le_rfl : marker ≤ marker)
    rw [Observation.Behavior.identity_apply] at hbound
    have he : app f marker =
        exprValue aConstructor budget (tests.realize budget) v (t.beta (.atom (.rigid a))) := by
      simp only [f, exprValue, Expr.evalClosed, Expr.evalClosedWith, Expr.denoteWith_aConstructor, Expr.denote_beta, Expr.denote_lam_apply,
        Expr.denote_atom]
      rfl
    have hd := app_mono (le_rfl : d ≤ d) hbound
    rw [he, htop, hbot] at hd
    exact not_le_of_gt bot_lt_top hd
  refine ⟨atoms, fun i => tests.realize_exact hs i, ?_⟩
  change app (app rawSemi f) ⊥ = ⊤
  rw [rawSemi_eq_semiCandidate, semiCandidate_raise hnot, top_apply]

end Hstar.GenericABind
