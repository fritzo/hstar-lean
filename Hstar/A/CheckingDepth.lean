module

public import Hstar.ConvergenceUndecidable
import Hstar.A.StagePairs
import Hstar.A.Reduction
import Mathlib.Computability.Halting
public import Hstar.A.Stopping

/-! # Checking a proposed depth on a two-valued result -/

@[expose] public noncomputable section

namespace Hstar.PartrecCompiler

open Observation (Behavior)
open Observation.Behavior AStopping
open ClosedLambda (termOf denote_termOf)

local notation "TOP" => (Top.top : Behavior)

/-- The callback's DIV observation has reached its final value at depth d. -/
def DepthCode (d k : Nat) : Prop :=
  ∃ t : Term, encodeTerm t = k ∧ Exact (Algebra.comp div (evalAt (Algebra.denote t))) d

private def doneAt (d : Nat) (f : Behavior) : Prop :=
  Exact (Algebra.comp div (evalAt f)) d

private theorem code_iff (d : Nat) (t : Term) :
    DepthCode d (encodeTerm t) ↔ doneAt d (Algebra.denote t) := by
  constructor
  · rintro ⟨u, hu, h⟩
    rwa [encodeTerm_injective hu] at h
  · exact fun h => ⟨_, rfl, h⟩

private theorem late (d : Nat) : ¬ doneAt d (widthProbe (d + 1)) := by
  unfold doneAt Exact
  rw [Behavior.comp_apply, Behavior.comp_apply, evalAt_apply, evalAt_apply,
    delay _ _ (by omega), ite_eq_left (by omega), widthProbe_top _ (by omega), div_bot, div_top]
  exact _root_.bot_ne_top

private theorem bottom (d : Nat) : doneAt d ⊥ := by
  have he : app aConstructor ⊥ = ⊥ := aBind_constant _ _ (fun r s => by rw [bot_apply, bot_apply])
  have hs := le_bot_iff.mp ((app_mono (stage_le d) (le_refl (⊥ : Behavior))).trans_eq he)
  unfold doneAt Exact
  rw [Behavior.comp_apply, Behavior.comp_apply, evalAt_apply, evalAt_apply, he, hs]

private theorem early (d : Nat) (hd : 0 < d) : doneAt d TOP := by
  have hs := (stage_callback d TOP _).mp le_rfl 0 hd
  rw [top_apply, top_apply] at hs
  have he : app (stage d) TOP = app aConstructor TOP :=
    le_antisymm (app_mono (stage_le d) le_rfl) (_root_.le_top.trans hs)
  unfold doneAt Exact
  rw [Behavior.comp_apply, Behavior.comp_apply, evalAt_apply, evalAt_apply, he]

private theorem mk {f g : Nat.Partrec.Code → Term} (hf : Computable fun c => encodeTerm (f c))
    (hg : Computable fun c => encodeTerm (g c)) :
    Computable fun c => encodeTerm (.app (f c) (g c)) :=
  Computable.succ.comp (Computable.succ.comp (Computable.succ.comp
    (Primrec₂.natPair.to_comp.comp hf hg)))

private def gate (U : Term) (x : Behavior) (c : Nat.Partrec.Code) : Term :=
  .app (.app (termOf force) (haltTerm U c)) (.app .k (termOf x))

private theorem compile_gate (U : Term) (x : Behavior) :
    Computable fun c => encodeTerm (gate U x c) :=
  mk (mk (Computable.const _) (computable_haltTerm U)) (Computable.const _)

private theorem gate_eq (U : Term)
    (hU : ∀ c : Nat.Partrec.Code,
      app (Algebra.denote U) (num (Encodable.encode c)) = natCode.val (c.eval 0))
    (x : Behavior) (c : Nat.Partrec.Code) [Decidable (c.eval 0).Dom] :
    (Algebra.denote (gate U x c) : Behavior) = if (c.eval 0).Dom then x else ⊥ := by
  change app (app (Algebra.denote (termOf force))
    (app (Algebra.denote U) (Algebra.denote (numTerm _))))
    (app (Algebra.denote .k) (Algebra.denote (termOf x))) = _
  rw [denote_termOf, denote_termOf, denote_numTerm, hU]
  split
  · rename_i h
    rw [natCode.val_of_mem (Part.get_mem h)]
    exact (force_num ((c.eval 0).get h) (app (Algebra.denote .k) x)).trans (k_apply _ _)
  · rename_i h
    rw [natCode.val_of_not_dom h, force_bot]

theorem depth_not_re (d : Nat) : ¬ REPred (DepthCode d) := by
  classical
  intro h
  obtain ⟨U, hU⟩ := exists_universal
  have hre : REPred fun c => DepthCode d (encodeTerm (gate U (widthProbe (d + 1)) c)) :=
    Partrec.comp h (compile_gate _ _)
  refine ComputablePred.halting_problem_not_re 0 (hre.of_eq fun c => ?_)
  rw [code_iff, gate_eq U hU]
  split
  · rename_i h
    exact iff_of_false (late d) (not_not.mpr h)
  · rename_i h
    exact iff_of_true (bottom d) h

theorem depth_complement_not_re (d : Nat) (hd : 0 < d) :
    ¬ REPred (fun k => ¬ DepthCode d k) := by
  classical
  intro h
  obtain ⟨U, hU⟩ := exists_universal
  let test (c : Nat.Partrec.Code) := Term.join (termOf (widthProbe (d + 1))) (gate U TOP c)
  have ht : Computable fun c => encodeTerm (test c) :=
    mk (Computable.const _) (compile_gate U TOP)
  have hre : REPred fun c => ¬ DepthCode d (encodeTerm (test c)) := Partrec.comp h ht
  refine ComputablePred.halting_problem_not_re 0 (hre.of_eq fun c => ?_)
  have he : (Algebra.denote (test c) : Behavior) =
      widthProbe (d + 1) ⊔ Algebra.denote (gate U TOP c) := by
    rw [← denote_termOf (widthProbe (d + 1))]
    exact Behavior.j_apply _ _
  rw [code_iff, he, gate_eq U hU]
  split
  · rename_i h
    rw [sup_top_eq]
    exact iff_of_false (not_not.mpr (early d hd)) (not_not.mpr h)
  · rename_i h
    rw [sup_bot_eq]
    exact iff_of_true (late d) h

end Hstar.PartrecCompiler
