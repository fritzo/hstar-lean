module

public import Hstar.Oracle.InductiveSup

/-! # A nondefinable supremum cut out by one pure equation -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.PartrecCompiler Hstar.ClosedLambda Hstar.QLess
open Cuts

local notation "ap" => Behavior.app
local notation "BOT" => embed (⊥ : Behavior)

def zeroFiber (s : Set Completion) (f : Completion) : Completion :=
  sSup {y | y ∈ s ∧ app f y = BOT}

theorem zeroFiber_eq (s : Set Completion) (f : Completion) :
    zeroFiber s f = ruleStep s f BOT := by
  apply le_antisymm
  · apply sSup_le
    exact fun y hy => ruleStep_le.mp le_rfl y hy.1 hy.2.le
  · exact ruleStep_le.mpr fun y hy h => le_sSup ⟨hy, le_antisymm h (embed_bot_le _)⟩

private theorem conv_iff (t : Term) : ConvergesCode (encodeTerm t) ↔
    (Algebra.denote t : Behavior) ≠ ⊥ := by
  rw [Behavior.denote_eq, ← Behavior.converges_iff_ne_bot]
  exact ⟨fun ⟨_, h, hc⟩ => encodeTerm_injective h ▸ hc, fun h => ⟨t, rfl, h⟩⟩

theorem Detects.re {b : Behavior} {p : ℕ → Prop} (h : Detects (embed b) p) : REPred p := by
  obtain ⟨f, hf, he⟩ := h
  let t (n : ℕ) := Term.app (termOf b) (.app (termOf probe) (numTerm (f n)))
  have ht : Primrec fun n => encodeTerm (t n) :=
    primrec_appIndex.comp (Primrec.const _) (primrec_appIndex.comp
      (Primrec.const _) (primrec_encodeNum.comp hf))
  have hre : REPred fun n => ConvergesCode (encodeTerm (t n)) :=
    Partrec.comp convergence_re ht.to_comp
  refine hre.of_eq fun n => ?_
  rw [conv_iff, ← he, app_embed]
  change ap (Algebra.denote (termOf b)) (ap (Algebra.denote (termOf probe))
    (Algebra.denote (numTerm (f n)))) ≠ ⊥ ↔ _
  rw [denote_termOf, denote_termOf, denote_numTerm]
  exact not_congr (embedding.injective.eq_iff.symm)

private theorem token_ne (n : ℕ) : ¬ embed (token n) ≤ BOT := by
  intro h
  have hh := Behavior.app_mono ((embed_le_iff _ _).mp h) (le_refl (ap probe (num n)))
  rw [token_probe, ite_eq_left rfl, Behavior.bot_apply] at hh
  exact Hstar.Plotkin.idB_ne_bot (le_antisymm hh _root_.bot_le)

theorem zeroFiber_nondefinable :
    ∃ t : Term, ∀ s : Set Completion, allPairs ⊆ s →
      let w := zeroFiber s (embed (Algebra.denote t))
      Detects w (fun n => ¬ ConvergesCode n) ∧ ∀ b : Behavior, w ≠ embed b := by
  classical
  have hp : PrimrecPred (fun p : ℕ => Found p.unpair.1 p.unpair.2) :=
    primrec_found.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  obtain ⟨e, he⟩ := Trees.exists_computesChild hp.decide.to_comp
  have hc : Trees.ComputesChild e (fun i n => Found n i) := by simpa using he
  refine ⟨termOf (premises e), fun s hs => ?_⟩
  rw [denote_termOf, zeroFiber_eq]
  have hd : Detects (ruleStep s (embed (premises e)) BOT) (fun n => ¬ ConvergesCode n) := by
    refine ⟨id, Primrec.id, fun n => ?_⟩
    obtain ⟨t, rfl⟩ := encodeTerm_surjective n
    dsimp only
    rw [ruleStep_probe hc hs, conv_iff, Behavior.denote_eq, ← Behavior.converges_iff_ne_bot,
      converges_iff_found]
    exact ⟨fun h ⟨i, hi⟩ => token_ne i (h i hi), fun h i hi => (h ⟨i, hi⟩).elim⟩
  refine ⟨hd, fun b hb => ?_⟩
  rw [hb] at hd
  exact convergence_undecidable
    (ComputablePred.computable_iff_re_compl_re'.mpr ⟨convergence_re, hd.re⟩)

end Hstar.Observation.Completion
