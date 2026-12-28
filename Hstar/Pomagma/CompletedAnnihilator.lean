module

public import Hstar.Pomagma.CompletedHybridOracle
public import Hstar.Oracle.Induction
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Pomagma.CompletedOrder
import Hstar.ConjunctionBounds

/-! # The greatest observation vanishing at a quoted bound

A single flat comparison per pure observation suffices. Enumerate free
terms, retaining an observation precisely when it sends the bound to BOT.
The resulting join acts on arbitrary completed inputs.
-/

@[expose] public noncomputable section

namespace Hstar.Pomagma.CompletedAnnihilator

open Hstar Hstar.Observation Hstar.Observation.Behavior Hstar.ClosedLambda
open Hstar.Pomagma.CompletedHybridCodes Hstar.Pomagma.CompletedHybridOracle
open Completion (embed app comp annihilator)

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "raw" => Semiset.sem OTerm.oracle
local notation "shape" => HuffmanCode.CodeShape.sum codeShapeL codeShapeR
local notation "quote" => PlotkinFlat.quote

/-- On free codes b and t, ask whether t b is below BOT, then return t's denotation. -/
def probe : Behavior :=
  lam3 (v2 ⋆ (cst Quoting.QAPP ⋆ v0 ⋆ v1) ⋆
    cst (quote (.app .k (termOf (⊥ : Behavior)))) ⋆ (cst Quoting.EVAL ⋆ v0))

private theorem probe_apply (o b t : Behavior) :
    Behavior.app (Behavior.app (Behavior.app probe o) b) t =
      Behavior.app (Behavior.app (Behavior.app o (Behavior.app (Behavior.app Quoting.QAPP t) b))
        (quote (.app .k (termOf (⊥ : Behavior))))) (Behavior.app Quoting.EVAL t) := by
  unfold probe
  beta

private theorem probe_eval (b t : Term) :
    app (app (app (embed probe) raw) (embed (quote b))) (embed (quote t)) =
      app (QLess.verdict (Behavior.app (Algebra.denote t) (Algebra.denote b) = ⊥))
        (embed (Algebra.denote t)) := by
  have hq (x y : Term) : QLess.QLESS (quote x) (quote y) =
      app (app raw (embed (quote x))) (embed (quote y)) := by
    change Semiset.sem (.app (.app .oracle (.const (quote x))) (.const (quote y))) = _
    have hc (v : Behavior) : Semiset.sem (.const v) = embed v := OTerm.osem_const v
    rw [Semiset.sem_app, Semiset.sem_app, hc, hc]
  have he : app (app (app (embed probe) raw) (embed (quote b))) (embed (quote t)) =
      app (QLess.QLESS (quote (.app t b)) (quote (.app .k (termOf (⊥ : Behavior)))))
        (embed (Algebra.denote t)) := by
    rw [hq]
    generalize raw = o
    approximate_completion
    rw [probe_apply, Quoting.QAPP_quote, Quoting.EVAL_quote]
  rw [he, QLess.QLESS_eq, QLess.sem_const, denote_termOf, Completion.embed_le_iff, le_bot_iff]
  rfl

/-- The raw oracle only receives flat questions. All observations are pure. -/
def wrap : Behavior :=
  lam2 (cst TESTCODE ⋆ v0 ⋆ (cst enumPlotkin ⋆ (cst probe ⋆ v1 ⋆
    (cst (Hstar.Oracle.HybridQLess.toFree shape) ⋆ (cst CODE ⋆ v0)))))

private theorem wrap_apply (o b : Behavior) :
    Behavior.app (Behavior.app wrap o) b =
      Behavior.app (Behavior.app TESTCODE b)
        (Behavior.app enumPlotkin (Behavior.app (Behavior.app probe o)
          (Behavior.app (Hstar.Oracle.HybridQLess.toFree shape) (Behavior.app CODE b)))) := by
  unfold wrap
  beta

def QANN : Completion := app (embed wrap) raw

theorem closed_qann : Completed.Closed QANN :=
  Completed.closed_app (Completed.closed_embed wrap) ⟨.oracle, rfl⟩

private theorem qann_val (t : HuffmanCode.CodeTerm shape) :
    app QANN (embed t.code) = app (embed enumPlotkin)
      (app (app (embed probe) raw) (embed (quote (Hstar.Oracle.HybridQLess.toTerm t)))) := by
  unfold QANN
  generalize raw = o
  approximate_completion
  have ht : Behavior.app TESTCODE t.code = Algebra.denote Term.identity :=
    CompletedHuffmanGame.testcode_val_pure codeShapeL codeShapeR t
  have hc : Behavior.app CODE t.code = t.code :=
    CompletedHuffmanGame.cast_code codeShapeL codeShapeR t
  rw [wrap_apply, ht, hc, Behavior.identity_apply, Hstar.Oracle.HybridQLess.toFree_code]

/-- Filtering pure observations gives exactly the greatest completed test. -/
theorem qann_eq {b : Completion} (hb : IsCode b) :
    app QANN b = annihilator (app (embed EVAL) b) := by
  obtain ⟨t, rfl⟩ := CompletedHuffmanGame.canonical_of_fixed_valid codeShapeL codeShapeR hb.1 hb.2
  have he : app (embed EVAL) (embed t.code) = embed t.denote :=
    CompletedHuffmanGame.eval_val codeShapeL codeShapeR t
  rw [qann_val t, he]
  apply le_antisymm
  · rw [enumPlotkin_le]
    intro c
    rw [probe_eval, Hstar.Oracle.HybridQLess.denote_toTerm, QLess.verdict]
    split
    next h =>
      rw [Completion.identity_apply, Completion.le_annihilator_iff, Completion.app_embed, h]
    next => rw [Completion.bot_apply]; exact Completion.embed_bot_le _
  · rw [← Completion.iSup_embed_below (annihilator _)]
    apply iSup_le
    intro h
    have hp := (Completion.le_annihilator_iff.mp h.property)
    rw [Completion.app_embed] at hp
    refine le_trans ?_ ((enumPlotkin_le _ _).mp le_rfl (termOf h.val))
    rw [probe_eval, Hstar.Oracle.HybridQLess.denote_toTerm, denote_termOf, QLess.verdict,
      ite_eq_left (Completion.embedding.injective hp), Completion.identity_apply]

theorem qann_additive {b : Completion} (hb : IsCode b) : Completed.additive (app QANN b) := by
  rw [qann_eq hb]
  exact (Completion.annihilator_additive _).join

theorem qann_vanish {b x : Completion} (hb : IsCode b) (hx : x ≤ app (embed EVAL) b) :
    app (app QANN b) x = BOT := by
  rw [qann_eq hb]
  exact Completion.annihilator_apply_of_le hx

theorem qann_detect {b x : Completion} (hb : IsCode b) (hx : ¬ x ≤ app (embed EVAL) b) :
    app (app QANN b) x = TOP := by
  rw [qann_eq hb]
  exact Completion.annihilator_apply_of_not_le hx

theorem le_qann {b h : Completion} (hb : IsCode b) (hh : app h (app (embed EVAL) b) = BOT) :
    h ≤ app QANN b := by
  rw [qann_eq hb]
  exact Completion.le_annihilator_iff.mpr hh

theorem qann_eval {b : Completion} (hb : IsCode b) : app (app QANN b) (app (embed EVAL) b) = BOT :=
  qann_vanish hb le_rfl

theorem qann_qbot : app QANN (embed QBOT) = embed Behavior.div := by
  rw [qann_eq isCode_qbot, eval_qbot]
  exact le_antisymm (Completed.le_div (Completion.annihilator_apply_of_le le_rfl).le)
    (Completion.le_annihilator_iff.mpr Completed.div_bot)

theorem qann_qtop : app QANN (embed QTOP) = BOT := by
  apply Completion.ext_app
  intro x
  rw [Completion.bot_apply]
  exact qann_vanish isCode_qtop ((Completion.le_embed_top _).trans_eq eval_qtop.symm)

/-- An observation on an arbitrary input reduces negated comparison on codes. -/
theorem qann_qnless {a b : Completion} (ha : IsCode a) (hb : IsCode b) :
    app (app QANN b) (app (embed EVAL) a) = app (app (app QNLESS a) b) TOP := by
  by_cases h : app (embed EVAL) a ≤ app (embed EVAL) b
  · rw [qann_vanish hb h, qnless_false ha.1 ha.2 hb.1 hb.2 h, Completion.bot_apply]
  rw [qann_detect hb h, qnless_true ha.1 ha.2 hb.1 hb.2 h, Completion.identity_apply]

/-- Forward invariance of a principal bound becomes a certificate inequality. -/
theorem qann_invariant {b f : Completion} (hb : IsCode b)
    (hf : app f (app (embed EVAL) b) ≤ app (embed EVAL) b) :
    comp (app QANN b) f ≤ app QANN b := by
  apply le_qann hb
  rw [Completion.comp_apply, qann_vanish hb hf]

/-- The recursive comparator itself fails the join law already at two valid codes. -/
theorem oless_not_additive : ¬ Completed.additive OLESS := by
  intro h
  let x := embed (Hstar.Oracle.BohmSeparation.ikfLiteralBasis.testable.encode 0)
  let b := app (embed (Algebra.denote .inr)) x
  have hb : IsCode b := isCode_inr_literal ⟨0, rfl⟩
  have clash : app (embed CODE) (embed QBOT ⊔ b) = TOP := by
    have he : embed QBOT = app (embed (Algebra.denote .inl))
        (embed (Behavior.inl (Behavior.inl (Algebra.denote .k)))) := (Completion.app_embed _ _).symm
    rw [he]
    exact code_join_inl_inr _ _
  have ht := oless_code_top_left clash
  rw [h] at ht
  have hi : app TOP (embed QBOT) ≤ I := by
    rw [← ht, Completion.sup_app]
    exact sup_le (oless_le_identity isCode_qbot.2 isCode_qbot.2)
      (oless_le_identity hb.2 isCode_qbot.2)
  rw [Completion.top_apply] at hi
  have hn := Completion.app_mono hi (le_refl BOT)
  rw [Completion.top_apply, Completion.identity_apply] at hn
  exact Completed.not_top_bot hn

/-- Even a non-additive strict observation must return TOP at TOP
unless it is identically BOT. In particular a nontrivial BOT/I test
cannot accept all completed inputs without a restriction on its domain. -/
theorem strict_boundary {f : Completion} (hs : app f BOT = BOT)
    (hn : ¬ f ≤ BOT) : app f TOP = TOP := by
  have h : ∃ b : Completion.Below f, b.val ≠ ⊥ := by
    by_contra! h
    exact hn ((Completion.iSup_embed_below _).ge.trans (iSup_le fun b => by rw [h b]))
  obtain ⟨b, hb⟩ := h
  have hbot := Completion.embed_app_le b.property (le_refl BOT)
  rw [hs, Completion.embed_le_iff, le_bot_iff] at hbot
  have htop := Completion.embed_app_le b.property (le_refl TOP)
  rw [Behavior.app_top_eq_top_of_strict_of_ne_bot b.val hbot hb] at htop
  exact le_antisymm (Completion.le_embed_top _) htop

end Hstar.Pomagma.CompletedAnnihilator
