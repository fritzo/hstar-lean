module

public import Mathlib.Order.WellFoundedSet
import Hstar.Oracle.CompletedClosure
import Mathlib.Order.Filter.AtTopBot.Basic
public import Hstar.A.CompletedPairs
public import Hstar.A.Eventual
public import Hstar.Pomagma.Completed
import Hstar.Oracle.CompletedLimits
import Hstar.Pomagma.CompletedFiniteClosure

/-! # Exact maximum instances for completed binders -/

@[expose] public noncomputable section

namespace Hstar.Pomagma.Completed

open Observation Filter Completion

local notation "A" => embed Behavior.aConstructor
local notation "P" => embed (Algebra.denote Term.intersection)
local notation "I" => (Algebra.denote Term.identity : Behavior)

private theorem sample_eq (b : Nat) (f : Completion) :
    ∃ r s : Behavior, Algebra.comp r s = I ∧
      app (embed (Behavior.samplePair b)) f = inst f (embed r) (embed s) := by
  refine ⟨_, _, Behavior.widthPair_exact (Behavior.sampleWidth b), ?_⟩
  unfold Behavior.samplePair Behavior.widthPair inst
  approximate_completion
  exact Behavior.pair_apply _ _ _

/-- It suffices that the sampled cast outputs for this callback are reverse
well-quasi-ordered. No chain condition on other outputs is needed. -/
theorem eventually_sample_of_reverse_wqo {c : Completion} (hc : isClosure c) (f : Completion)
    (hw : (Set.range fun b => app c (app (embed (Behavior.samplePair b)) f)).PartiallyWellOrderedOn
      (· ≥ ·)) :
    ∀ᶠ b in atTop, app c (app (embed (Behavior.samplePair b)) f) = app c (app A f) := by
  let y := fun b => app c (app (embed (Behavior.samplePair b)) f)
  by_contra h
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  obtain ⟨g, hg⟩ := hw.exists_monotone_subseq (f := fun n => y (φ n))
    (fun n => ⟨φ n, rfl⟩)
  let b := φ (g 0)
  obtain ⟨n, hn⟩ := eventually_atTop.1 (samplePair_eventually_comparison f (y b))
  have hn' : n ≤ φ (g n) := (g.strictMono.id_le n).trans (hφ.id_le _)
  have hle : app A f ≤ y b := (hn _ hn').mp ((extensive hc _).trans (hg 0 n (Nat.zero_le _)))
  apply hbad (g 0)
  exact le_antisymm
    (app_mono le_rfl (app_mono ((embed_le_iff _ _).mpr (Behavior.samplePair_le b)) le_rfl))
    ((app_mono le_rfl hle).trans_eq (idempotent hc _))

theorem aComm_comp_of_reverse_wqo (h : Completion) {c : Completion} (hc : isClosure c)
    (hw : (Set.range (app c)).PartiallyWellOrderedOn (· ≥ ·)) :
    aComm (comp h c) := by
  apply aComm_comp_of_attained
  intro f
  refine (eventually_sample_of_reverse_wqo hc f ?_).exists
  exact hw.mono (by rintro _ ⟨b, rfl⟩; exact ⟨_, rfl⟩)

/-- A finite closure fixing all exact instances forces eventual equality
before casting. -/
theorem finiteClosure_eventually_maximum {c : Completion} (hc : finiteClosure c) (f : Completion)
    (hf : ∀ r s : Behavior, Algebra.comp r s = I →
      app c (inst f (embed r) (embed s)) = inst f (embed r) (embed s)) :
    ∀ᶠ b in atTop, app (embed (Behavior.samplePair b)) f = app A f := by
  refine (finiteClosure_eventually_sample hc f).mono fun b hb => ?_
  refine le_antisymm (app_mono ((embed_le_iff _ _).mpr (Behavior.samplePair_le b)) le_rfl)
    ((extensive hc.1 _).trans_eq ?_)
  rw [← hb]
  obtain ⟨r, s, he, hs⟩ := sample_eq b f
  rw [hs, hf r s he]

theorem finiteClosure_maximum {c : Completion} (hc : finiteClosure c) (f : Completion)
    (hf : ∀ r s : Behavior, Algebra.comp r s = I →
      app c (inst f (embed r) (embed s)) = inst f (embed r) (embed s)) :
    ∃ r s : Behavior, Algebra.comp r s = I ∧ inst f (embed r) (embed s) = app A f := by
  obtain ⟨b, hb⟩ := (finiteClosure_eventually_maximum hc f hf).exists
  obtain ⟨r, s, he, hs⟩ := sample_eq b f
  exact ⟨r, s, he, hs.symm.trans hb⟩

theorem finiteClosure_bind {c : Completion} (hc : finiteClosure c) (f : Completion)
    (hf : ∀ r s : Behavior, Algebra.comp r s = I →
      c ≤ inst f (embed r) (embed s) ∧ isClosure (inst f (embed r) (embed s))) :
    finiteClosure (app A f) := by
  have hfix : ∀ r s : Behavior, Algebra.comp r s = I →
      app (app P c) (inst f (embed r) (embed s)) = inst f (embed r) (embed s) := by
    intro r s he
    obtain ⟨hle, hcl⟩ := hf r s he
    rw [intersection_apply, sup_eq_right.mpr hle]
    exact hcl
  obtain ⟨r, s, he, hs⟩ := finiteClosure_maximum (finiteClosure_intersection_curried hc) f hfix
  rw [← hs]
  exact finiteClosure_of_le hc (hf r s he).2 (hf r s he).1

end Hstar.Pomagma.Completed
