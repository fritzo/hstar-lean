module

public import Hstar.Oracle.CompletedApplication
public import Hstar.Oracle.Quoting
import Mathlib.Tactic.Bound.Init

/-! # Semisets of syntax trees in the observation completion

A box passes one whole syntax tree to a consumer. The join ranges over
the results of the consumer, so repeated uses share the same spelling.
-/

@[expose] public noncomputable section

namespace Hstar

open ClosedLambda Observation Observation.Behavior PlotkinFlat Quoting
open Completion (embed)
open Plotkin (idB idB_ne_bot)

/-- Enumeration also gives the exact supremum in the trace completion. -/
theorem PlotkinFlat.embed_each (f : Behavior) :
    embed (app each f) = ⨆ t, embed (app f (quote t)) := by
  apply le_antisymm
  · have h (l : List Term) : embed (joinOver l f) ≤ ⨆ t, embed (app f (quote t)) := by
      induction l with
      | nil => exact Completion.embed_bot_le _
      | cons t l ih => exact (Completion.embed_sup_le_iff _ _ _).mpr ⟨le_iSup (fun u => embed (app f (quote u))) t, ih⟩
    intro args ha
    have hf : ofCode f.out = f := Quotient.out_eq _
    change args ∈ (app each f).traces at ha
    rw [← hf, mem_traces_app, each, traces_fixed] at ha
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    rw [← mem_traces_app, hf, unfold_each] at hn
    exact h _ hn
  · exact iSup_le fun t => (Completion.embed_le_iff _ _).mpr (le_each f t)

namespace Semiset

/-- The empty family denotes bottom. -/
def pack (s : Set Term) : Completion := ⨆ t ∈ s, embed (box (quote t))

theorem member_le {s : Set Term} {t : Term} (h : t ∈ s) : embed (box (quote t)) ≤ pack s :=
  le_iSup_of_le t (le_iSup_of_le h le_rfl)

theorem pack_mono {s r : Set Term} (h : s ⊆ r) : pack s ≤ pack r :=
  iSup_le fun _ => iSup_le fun ht => member_le (h ht)

theorem pack_singleton (t : Term) : pack {t} = embed (box (quote t)) := by
  simp [pack]

/-- A completed consumer can be applied to each complete alternative. -/
theorem consume (s : Set Term) (f : Completion) :
    Completion.app (pack s) f = ⨆ t ∈ s, Completion.app f (embed (quote t)) := by
  apply le_antisymm
  · refine iSup_le fun b => iSup_le fun g => ?_
    intro args ha
    change args ∈ (app b.val g.val).traces at ha
    have hg : ofCode g.val.out = g.val := Quotient.out_eq _
    rw [← hg, mem_traces_app] at ha
    obtain ⟨t, ht⟩ := (Completion.mem_iSup _ _).mp (b.property ha)
    obtain ⟨hs, h⟩ := (Completion.mem_iSup _ _).mp ht
    rw [Completion.mem_embed, ← mem_traces_app, hg, box_apply] at h
    exact (Completion.mem_iSup _ _).mpr ⟨t, (Completion.mem_iSup _ _).mpr
      ⟨hs, Completion.embed_app_le g.property le_rfl h⟩⟩
  · refine iSup_le fun t => iSup_le fun ht => iSup_le fun g => iSup_le fun x => ?_
    have h := Completion.embed_app_le (member_le ht) g.property
    rw [box_apply] at h
    exact ((Completion.embed_le_iff _ _).mpr
      (app_mono le_rfl ((Completion.embed_le_iff _ _).mp x.property))).trans h

theorem consume_pure (s : Set Term) (f : Behavior) :
    Completion.app (pack s) (embed f) = ⨆ t ∈ s, embed (app f (quote t)) := by
  simp only [consume, Completion.app_embed]

open Classical in
theorem contains (s : Set Term) (t : Term) :
    Completion.app (pack s) (embed (app eqC (quote t))) =
      embed (if t ∈ s then idB else ⊥) := by
  classical
  simp only [consume_pure, eq_quote]
  by_cases h : t ∈ s
  · rw [ite_eq_left h]
    refine le_antisymm (iSup_le fun u => iSup_le fun _ => ?_)
      (le_iSup_of_le t (le_iSup_of_le h ?_))
    · split_ifs
      · exact le_rfl
      · exact Completion.embed_bot_le _
    · simp
  · rw [ite_eq_right h]
    refine le_antisymm (iSup_le fun u => iSup_le fun hu => ?_) (Completion.embed_bot_le _)
    rw [ite_eq_right (show t ≠ u from fun e => h (e.symm ▸ hu))]

theorem pack_le_iff (s r : Set Term) : pack s ≤ pack r ↔ s ⊆ r := by
  refine ⟨fun h t ht => ?_, pack_mono⟩
  by_contra hn
  have he := Completion.embed_app_le ((member_le ht).trans h) (le_refl (embed (app eqC (quote t))))
  rw [contains, ite_eq_right hn, box_apply, eq_quote, ite_eq_left rfl, Completion.embed_le_iff] at he
  exact idB_ne_bot (le_bot_iff.mp he)

/-- All spellings of one pure behavior, indexed by the behavior alone. -/
def name (x : Behavior) : Completion := pack {t | Algebra.denote t = x}

theorem name_le_iff (x y : Behavior) : name x ≤ name y ↔ x = y := by
  rw [name, name, pack_le_iff]
  constructor
  · intro h
    exact (denote_termOf x).symm.trans (h (show termOf x ∈ _ from denote_termOf x))
  · rintro rfl
    exact Set.Subset.rfl

theorem eval_name (x : Behavior) : Completion.app (name x) (embed EVAL) = embed x := by
  rw [name, consume_pure]
  refine le_antisymm (iSup_le fun t => iSup_le fun ht => ?_)
    (le_iSup_of_le (ClosedLambda.termOf x) (le_iSup_of_le (ClosedLambda.denote_termOf x) ?_))
  · rw [EVAL_quote, show Algebra.denote t = x from ht]
  · rw [EVAL_quote, ClosedLambda.denote_termOf]

end Semiset

end Hstar
