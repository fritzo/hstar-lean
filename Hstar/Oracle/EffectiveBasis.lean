module

import Hstar.Archive.PlotkinRE
public import Hstar.Oracle.Profile

/-! # An effective obstruction to nondefinable residual induction -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion

open Hstar.PartrecCompiler Hstar.ClosedLambda Hstar.PlotkinFlat Hstar.Quoting
open Profile QLess.Trees

local notation "ap" => Behavior.app

def generated (p : ℕ → Prop) := ⨆ n, ⨆ (_ : p n), embed (val n)

theorem generated_pure {p : ℕ → Prop} (hp : REPred p) :
    ∃ b, generated p = embed b := by
  obtain ⟨w, hw⟩ := semidecides_of_re (W := fun t => p (encodeTerm t)) (hp.of_eq fun n => by
    obtain ⟨t, rfl⟩ := encodeTerm_surjective n
    exact ⟨fun h => ⟨t, rfl, h⟩, fun ⟨_, he, h⟩ => he ▸ h⟩)
  let f := lam1 ((cst w ⋆ (cst decP ⋆ v0)) ⋆ (cst EVAL ⋆ (cst decP ⋆ v0)))
  have hh (t : Term) : ap f (num (encodeTerm t)) =
      ap (ap w (quote t)) (Algebra.denote t) := by
    have he (x : Behavior) : ap f x = ap (ap w (ap decP x)) (ap EVAL (ap decP x)) := by
      unfold f
      beta
    rw [he, decP_num, EVAL_quote]
  refine ⟨ap rows f, le_antisymm (iSup_le fun n => iSup_le fun hn => ?_)
    ((embed_rows_le _ _).mpr fun n => ?_)⟩
  · obtain ⟨t, rfl⟩ := encodeTerm_surjective n
    have h := (embed_rows_le f _).mp le_rfl (encodeTerm t)
    rw [hh, (hw t).1 hn, Plotkin.id_app] at h
    rw [val_encode]
    exact h
  · obtain ⟨t, rfl⟩ := encodeTerm_surjective n
    rw [hh]
    by_cases h : p (encodeTerm t)
    · rw [(hw t).1 h, Plotkin.id_app, ← val_encode]
      exact le_iSup_of_le _ (le_iSup_of_le h le_rfl)
    · rw [(hw t).2 h, Behavior.bot_apply]
      exact embed_bot_le _

/-- A sound r.e. family only has to cover the observations, with no requirement
that it enumerate every solution or dominate each solution individually. -/
theorem Additive.effective_iff {f : Completion} (hf : Additive f) (g : Completion) :
    (∃ b, covariantSup f g = embed b) ↔
      ∃ p : ℕ → Prop, REPred p ∧
        (∀ n, p n → app f (embed (val n)) ≤ app g (covariantSup f g)) ∧
        ∀ y, app f y ≤ app g (generated p) → y ≤ generated p := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨i, rfl⟩ := onto b
    have he : generated (fun n => n = i) = covariantSup f g := by
      rw [hb]
      exact le_antisymm (iSup_le fun n => iSup_le fun h => by rw [h])
        (le_iSup_of_le i (le_iSup_of_le rfl le_rfl))
    refine ⟨fun n => n = i, (Primrec.eq.comp Primrec.id (Primrec.const i)).computablePred.to_re,
      fun n hn => ?_, ?_⟩
    · subst n
      exact (hf.reflect g _).mp hb.ge
    · rw [he]
      exact fun _ => covariantSup_closed
  · rintro ⟨p, hp, hs, hc⟩
    obtain ⟨b, hb⟩ := generated_pure hp
    exact ⟨b, (le_antisymm (show covariantSup f g ≤ generated p from sInf_le hc)
      (iSup_le fun n => iSup_le fun hn => covariantSup_closed (hs n hn))).trans hb⟩

theorem Additive.not_re {f : Completion} (hf : Additive f) {g : Completion}
    (h : ∀ b, covariantSup f g ≠ embed b) :
    ¬ REPred (fun n => app f (embed (val n)) ≤ app g (covariantSup f g)) := by
  intro hr
  let p := fun n => app f (embed (val n)) ≤ app g (covariantSup f g)
  have he : generated p = covariantSup f g := by
    refine le_antisymm ?_ ?_
    · unfold generated
      exact iSup_le fun n => iSup_le fun hn => (hf.reflect g _).mpr hn
    refine (iSup_embed_below (covariantSup f g)).ge.trans (iSup_le fun b => ?_)
    obtain ⟨n, hn⟩ := onto b.val
    rw [← hn]
    exact le_iSup_of_le n (le_iSup_of_le ((hf.reflect g _).mp (by rw [hn]; exact b.property)) le_rfl)
  obtain ⟨b, hb⟩ := generated_pure hr
  exact h b (he.symm.trans hb)

end Hstar.Observation.Completion
