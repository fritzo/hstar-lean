module

public import Hstar.Oracle.InductiveSup
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits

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

/-- Neither external construction is a completed operation in the
premise function, already on the two constant extremes. -/
theorem no_uniform_rule {s : Set Completion} (hs : allPairs ⊆ s) (o : Completion) :
    (¬ ∀ f : Behavior, app o (embed f) = zeroFiber s (embed f)) ∧
    (¬ ∀ f : Behavior, app o (embed f) = inductiveSup s (embed f)) := by
  have hn : ¬ embed (Top.top : Behavior) ≤ BOT := fun h =>
    Behavior.bot_ne_top (le_antisymm _root_.bot_le ((embed_le_iff _ _).mp h))
  have lo : embed (token 0) ≤ zeroFiber s BOT := le_sSup ⟨hs (token_mem _), bot_apply _⟩
  have hi : inductiveSup s (embed (Top.top : Behavior)) ≤ BOT := by
    apply sInf_le
    intro y _ hy
    rw [top_apply] at hy
    exact (hn hy).elim
  have h (f : Completion) : zeroFiber s f ≤ inductiveSup s f := by
    apply sSup_le
    intro y hy
    exact inductiveSup_closed s f y hy.1 (hy.2.trans_le (embed_bot_le _))
  have hm := app_mono (le_refl o) (embed_bot_le (embed (Top.top : Behavior)))
  constructor
  · intro he
    rw [he, he] at hm
    exact token_ne 0 (lo.trans (hm.trans ((h _).trans hi)))
  · intro he
    rw [he, he] at hm
    exact token_ne 0 (lo.trans ((h _).trans (hm.trans hi)))

end Hstar.Observation.Completion
