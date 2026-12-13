module

public import Hstar.Oracle.BindStrength
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.Coupled
import Hstar.Oracle.QLessPredicates
public import Hstar.Oracle.AllNum
import Hstar.Oracle.AllNumUpper

/-! # Accessibility by self-reference, without a stratification guard -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.AllNum

open Hstar.ClosedLambda Hstar.EffectiveHierarchy Hstar.QLess
open Hstar.PartrecCompiler (num numTerm denote_numTerm encodeTerm primrec_encodeNum)
open Hstar.PlotkinFlat (quote)
open Hstar.Quoting (QAPP QAPP_quote fixTerm denote_fixTerm)
open Hstar.Plotkin (idB idB_ne_bot)
open Trees (ComputesChild quoteNumeral quoteNumeral_num)

local notation "ap" => Behavior.app
local notation "I" => embed idB
local notation "BOT" => embed (⊥ : Behavior)

def family (e : Behavior) := lam4 ((cst e ⋆ v2 ⋆ v0) ⋆
  (v1 ⋆ (cst QAPP ⋆ v3 ⋆ (cst quoteNumeral ⋆ v0))) ⋆ cst idB)

def program (e : Behavior) (n : ℕ) := Term.app (fixTerm (family e)) (numTerm n)

variable {e : Behavior} {r : ℕ → ℕ → Prop}

open Classical in
theorem program_row (he : ComputesChild e r) (x : Completion) (n i : ℕ) :
    row x (program e n) i = if r i n then app x (embed (quote (program e i))) else I := by
  have hp (o : Behavior) : ap (ap (Algebra.denote (program e n)) o) (num i) =
      if r i n then ap o (quote (program e i)) else idB := by
    have hh (a : Behavior) : ap (ap (ap (ap (family e) a) (num n)) o) (num i) =
        ap (ap (ap (ap e (num n)) (num i)) (ap o (ap (ap QAPP a) (ap quoteNumeral (num i))))) idB := by
      unfold family
      beta
    change ap (ap (ap (Algebra.denote (fixTerm (family e))) (Algebra.denote (numTerm n))) o) _ = _
    rw [denote_fixTerm, denote_numTerm, hh, he, quoteNumeral_num, QAPP_quote]
    split
    · exact Behavior.k_apply _ _
    · exact Behavior.falseSelector_apply _ _
  unfold row run
  split
  next h =>
    approximate_completion
    simpa only [ite_eq_left h] using hp _
  next h =>
    approximate_completion
    simpa only [ite_eq_right h] using hp _

open Classical in
theorem accessible (he : ComputesChild e r) (n : ℕ) :
    app oracle (embed (quote (program e n))) = if Acc r n then I else BOT := by
  have bound : ∀ m, app oracle (embed (quote (program e m))) ≤ if Acc r m then I else BOT := by
    apply step.lfp_induction (p := fun x => ∀ m,
      app x (embed (quote (program e m))) ≤ if Acc r m then I else BOT)
    · intro x hx _ m
      have hs : safe x (program e m) := by
        intro i
        rw [program_row he]
        split
        · exact (hx i).trans (by split <;> first | exact le_rfl | exact embed_bot_le _)
        · exact le_rfl
      rw [step_quote, answer, ite_eq_left hs]
      split
      next hp =>
        have ha : Acc r m := Acc.intro m fun i hi => by
          by_contra hn
          have hh := hp i
          rw [program_row he, ite_eq_left hi] at hh
          have hb := hh.trans (hx i)
          rw [ite_eq_right hn, embed_le_iff] at hb
          exact idB_ne_bot (le_antisymm hb _root_.bot_le)
        rw [ite_eq_left ha]
      next => exact embed_bot_le _
    · intro s h m
      rw [sSup_eq_iSup, iSup_app_embed]
      refine iSup_le fun x => ?_
      rw [iSup_app_embed]
      exact iSup_le fun hx => h x hx m
  split
  next h =>
    induction h with
    | intro m _ ih =>
      apply (exact_iff _).mpr
      intro i
      rw [program_row he]
      split
      next hi => exact ih i hi
      next => rfl
  next h => exact le_antisymm ((bound n).trans_eq (ite_eq_right h)) (embed_bot_le _)

theorem answers {p : ℕ → Prop} (hp : Coanalytic p) : Answers oracle p := by
  classical
  obtain ⟨edge, root, hedge, hroot, ha⟩ := hp.has_computable_accessibility
  obtain ⟨e, he⟩ := Trees.exists_computesChild hedge.to_comp
  obtain ⟨a, ha'⟩ := Trees.realizes_nat hroot.to_comp
  let h := lam1 (cst QAPP ⋆ cst (quote (fixTerm (family e))) ⋆ (cst quoteNumeral ⋆ (cst a ⋆ v0)))
  refine ⟨h, fun n => ?_⟩
  have hh : ap h (num n) = quote (program e (root n)) := by
    unfold h
    simp only [lam1_apply, Algebra.eval, eval_cst, Fin.cases_zero]
    change ap (ap QAPP _) (ap quoteNumeral (ap a (num n))) = _
    rw [ha', quoteNumeral_num, QAPP_quote]
    rfl
  rw [hh, accessible he, ← ha]

theorem boolean (p : ℕ → Prop) : (∃ t, Decides oracle t p) ↔ Hyperarithmetical p := by
  classical
  refine ⟨?_, fun h => decide_of_answers (answers h.1) (answers h.2)⟩
  rintro ⟨t, h⟩
  have ht : Primrec fun n => encodeTerm (.app t (numTerm n)) :=
    primrec_appIndex.comp (Primrec.const _) primrec_encodeNum
  have obs (xs : List Term) := coanalytic ht (a := fun _ => xs) (Primrec.const _)
  let top := termOf (Top.top : Behavior)
  let bot := termOf (⊥ : Behavior)
  exact ⟨(obs [top, bot]).congr fun n => by rw [h n]; exact (selector_trace (p n)).1,
    (obs [bot, top]).congr fun n => by rw [h n]; exact (selector_trace (p n)).2⟩

end Hstar.Observation.Completion.AllNum
