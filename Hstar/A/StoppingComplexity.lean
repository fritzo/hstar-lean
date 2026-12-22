module

public import Hstar.A.Trial
public import Hstar.ConvergenceUndecidable
public import Hstar.A.Stopping
public import Hstar.Polynomial.FiniteWitness
import Hstar.A.StagePairs

/-! # No computable uniform depth even for a single two-valued observation -/

@[expose] public noncomputable section

namespace Hstar.PartrecCompiler

open Observation (Behavior)
open Observation.Behavior AStopping
open ClosedLambda (termOf denote_termOf)

local notation "TOP" => (Top.top : Behavior)
local notation "CB" => (app (Algebra.denote Term.c) (Algebra.denote Term.b) : Behavior)

private def appendBot : Behavior := app CB (evalAt ⊥)

private theorem appendBot_apply (f : Behavior) :
    app appendBot f = Algebra.comp f (evalAt ⊥) :=
  Algebra.c_apply (Algebra.denote .b) (evalAt ⊥) f

private def bottomStack : Behavior :=
  app (app recC (stackMap [])) (app (Algebra.denote .k) appendBot)

private theorem bottomStack_num (n : Nat) :
    app bottomStack (num n) = stackMap (List.replicate n ⊥) := by
  unfold bottomStack
  induction n with
  | zero => exact rec_zero _ _
  | succ n ih =>
    rw [rec_succ, k_apply, ih, appendBot_apply, List.replicate_succ, stackMap]

private def probeProgram : Behavior :=
  Algebra.comp CB (Algebra.comp appendBot (Algebra.comp appendBot bottomStack))

private theorem probeProgram_num (n : Nat) :
    app probeProgram (num n) = widthProbe (n + 1) := by
  rw [probeProgram, Behavior.comp_apply, Behavior.comp_apply, Behavior.comp_apply,
    bottomStack_num, appendBot_apply, appendBot_apply, widthProbe, List.replicate_succ, stackMap]

private theorem diagonal_program : ∃ U : Term, ∀ c : Nat.Partrec.Code,
    app (Algebra.denote U) (num (Encodable.encode c)) =
      natCode.val (c.eval (Encodable.encode c)) := by
  have hp : Nat.Partrec fun n => (Denumerable.ofNat Nat.Partrec.Code n).eval n :=
    Partrec.nat_iff.mp (Nat.Partrec.Code.eval_part.comp
      (Computable.ofNat Nat.Partrec.Code) Computable.id)
  obtain ⟨u, hu⟩ := Nat.Partrec.Code.exists_code.mp hp
  obtain ⟨U, hU⟩ := exists_program u
  refine ⟨U, fun c => ?_⟩
  rw [hU, hu]
  simp

/-- A single callback can delay its first success beyond any proposed
total computable bound on the callback's own code. -/
theorem diagonal_widthProbe {bound : Nat → Nat} (hb : Computable bound) :
    ∃ t : Term, (Algebra.denote t : Behavior) = widthProbe (bound (encodeTerm t) + 1) := by
  obtain ⟨U, hU⟩ := diagonal_program
  let wrap (n : Nat) := Term.app (termOf probeProgram) (.app U (numTerm n))
  have hw : Computable fun n => encodeTerm (wrap n) := by
    have mk {f : Nat → Term} (u : Term) (hf : Computable fun n => encodeTerm (f n)) :
        Computable fun n => encodeTerm (.app u (f n)) :=
      Computable.succ.comp (Computable.succ.comp (Computable.succ.comp
        (Primrec₂.natPair.to_comp.comp (Computable.const _) hf)))
    exact mk _ (mk _ primrec_encodeNum.to_comp)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (hb.comp hw).partrec)
  refine ⟨wrap (Encodable.encode c), ?_⟩
  change app (Algebra.denote (termOf probeProgram))
    (app (Algebra.denote U) (Algebra.denote (numTerm (Encodable.encode c)))) = _
  rw [denote_termOf, denote_numTerm, hU, hc]
  change app probeProgram (natCode.val (Part.some (bound (encodeTerm (wrap (Encodable.encode c)))))) = _
  rw [natCode_val_some, probeProgram_num]

/-- Even choosing an arbitrary depth separately for each trial cannot
compensate for a total computable bound on width. -/
theorem no_computable_width {bound : Nat → Nat} (hb : Computable bound) :
    ∃ t : Term,
      (∀ w ≤ bound (encodeTerm t), ∀ d,
        app (Algebra.denote (ATrial.trial w d)) (Algebra.denote t) = ⊥) ∧
      app aConstructor (Algebra.denote t) = TOP := by
  obtain ⟨t, ht⟩ := diagonal_widthProbe hb
  refine ⟨t, ?_, ?_⟩
  · intro w hw d
    rw [ht, ATrial.trial_denote, Behavior.pair_apply, widthProbe_apply, missed w _ (by omega)]
    exact admissible_strict (retract_admissible_of_le (stage_le d) w)
  · rw [ht, widthProbe_top _ (by omega)]

theorem no_computable_depth {bound : Nat → Nat} (hb : Computable bound) :
    ∃ t : Term,
      (∀ i ≤ bound (encodeTerm t), app (stage i) (Algebra.denote t) = ⊥) ∧
      app aConstructor (Algebra.denote t) = TOP := by
  obtain ⟨t, ht⟩ := diagonal_widthProbe hb
  refine ⟨t, ?_, ?_⟩
  · intro i hi
    rw [ht, delay _ _ (by omega), ite_eq_left (by omega)]
  · rw [ht, widthProbe_top _ (by omega)]

/-- Postcomposing every callback observation with the same two-valued
cast does not make a uniform depth computable. -/
theorem no_computable_div_depth {bound : Nat → Nat} (hb : Computable bound) :
    ∃ t : Term, ¬ Exact (Algebra.comp div (evalAt (Algebra.denote t))) (bound (encodeTerm t)) := by
  obtain ⟨t, ht, htop⟩ := no_computable_depth hb
  refine ⟨t, fun he => ?_⟩
  unfold Exact at he
  rw [Behavior.comp_apply, Behavior.comp_apply, evalAt_apply, evalAt_apply,
    ht _ le_rfl, htop, div_bot, div_top] at he
  exact _root_.bot_ne_top he

end Hstar.PartrecCompiler
