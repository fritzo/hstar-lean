module

public import Hstar.Oracle.QuotationRules

/-! # Three order laws determine quotation among packed semisets

Evaluation gives one inequality for each spelling. To prove the other,
follow a finite observation through applications. Order reflection
prevents a successful observation from being replaced by bottom.
-/

@[expose] public noncomputable section

namespace Hstar.Semiset

open Observation Observation.Behavior PlotkinFlat Quoting ClosedLambda
open Completion (embed)

/-- All pairwise applications, expanding each result to its full name. -/
def applyPacked (s r : Set Term) : Completion :=
  ⨆ t ∈ s, ⨆ u ∈ r, name (app (Algebra.denote t) (Algebra.denote u))

/-- This operation agrees with the finite program on all represented
inputs, even empty or mixed samples. -/
theorem qapp_packed {a b : OTerm} {s r : Set Term} (ha : sem a = pack s) (hb : sem b = pack r) :
    sem (qapp a b) = applyPacked s r := by
  rw [qapp, binary, consume_term ha, applyPacked]
  refine iSup_congr fun t => iSup_congr fun _ => ?_
  refine (OTerm.osem_comp_apply _ _ _).trans ?_
  refine (consume_term hb _).trans ?_
  refine iSup_congr fun u => iSup_congr fun _ => ?_
  exact applyRow_spec t u

/-- The values of the candidate unary function are packed by construction.
The three clauses have at most two free variables each. -/
structure QuotationLaws (q : Behavior → Set Term) : Prop where
  eval_le : ∀ x, Completion.app (names q x) (embed EVAL) ≤ embed x
  reflect : ∀ x y, names q x ≤ names q y → x = y
  apply_le : ∀ x y, applyPacked (q x) (q y) ≤ names q (app x y)

namespace QuotationLaws

variable {q : Behavior → Set Term} (h : QuotationLaws q)
include h

theorem nonempty (x : Behavior) : (q x).Nonempty := by
  by_contra he
  have hx (y : Behavior) : x = y :=
    h.reflect _ _ (pack_mono fun t ht => (he ⟨t, ht⟩).elim)
  exact Behavior.bot_ne_top ((hx ⊥).symm.trans (hx Top.top))

theorem below {x : Behavior} {t : Term} (ht : t ∈ q x) : Algebra.denote t ≤ x := by
  have he := h.eval_le x
  rw [names, consume_pure] at he
  have ht' := le_trans (le_iSup_of_le t (le_iSup_of_le ht le_rfl)) he
  rwa [EVAL_quote, Completion.embed_le_iff] at ht'

theorem transport {x y : Behavior} {t u : Term} (ht : t ∈ q x) (hu : u ∈ q y) :
    name (app (Algebra.denote t) (Algebra.denote u)) ≤ names q (app x y) := by
  refine le_trans ?_ (h.apply_le x y)
  unfold applyPacked
  exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le u (le_iSup_of_le hu le_rfl)))

/-- An application producing bottom forces its intended result to be bottom. -/
theorem reflect_bot {x : Behavior} (hx : name ⊥ ≤ names q x) : x = ⊥ := by
  have hb : names q ⊥ ≤ name ⊥ := pack_mono fun _ ht => le_bot_iff.mp (h.below ht)
  exact (h.reflect _ _ (hb.trans hx)).symm

private theorem preserves_nil {x : Behavior} {t : Term} (ht : t ∈ q x)
    (hx : [] ∈ x.traces) : [] ∈ (Algebra.denote t : Behavior).traces := by
  by_contra hn
  have he : (Algebra.denote t : Behavior) = ⊥ := by
    apply le_bot_iff.mp
    apply (traces_le_iff _ _).mp
    intro args ha
    exfalso
    apply hn
    rw [Behavior.denote_eq] at ha ⊢
    exact (Observation.probe_nil _).mpr (Observation.Probe.converges ha)
  obtain ⟨u, hu⟩ := h.nonempty Top.top
  have hm := h.transport ht hu
  rw [he, bot_apply] at hm
  have hx' := (nil_mem_traces_iff x).mp hx
  rw [h.reflect_bot hm, traces_bot] at hx'
  exact hx'

theorem exact_spelling {x : Behavior} {t : Term} (ht : t ∈ q x) : Algebra.denote t = x := by
  refine le_antisymm (h.below ht) ((traces_le_iff _ _).mp ?_)
  intro args ha
  induction args generalizing t x with
  | nil => exact h.preserves_nil ht ha
  | cons c cs ih =>
    obtain ⟨u, hu⟩ := h.nonempty (ofCode c)
    have hm := h.transport ht hu
    have hv : Term.app t u ∈ q (app x (ofCode c)) :=
      (pack_le_iff _ _).mp hm (show (Algebra.denote (.app t u) : Behavior) = _ from rfl)
    rw [← mem_traces_app] at ha ⊢
    exact traces_mono (app_mono le_rfl (h.below hu)) (ih hv ha)

/-- Neither a seed axiom nor equality in either computational law is needed. -/
theorem unique : names q = name := by
  funext x
  refine le_antisymm (pack_mono fun t ht => h.exact_spelling ht) ?_
  obtain ⟨t, ht⟩ := h.nonempty Plotkin.idB
  obtain ⟨u, hu⟩ := h.nonempty x
  have hm := h.transport ht hu
  rwa [h.exact_spelling ht, h.exact_spelling hu, Plotkin.id_app] at hm

end QuotationLaws

theorem quotationLaws_iff (q : Behavior → Set Term) :
    QuotationLaws q ↔ names q = name := by
  refine ⟨QuotationLaws.unique, fun h => ⟨?_, ?_, ?_⟩⟩
  · intro x
    rw [h, eval_name]
  · intro x y
    rw [h, name_le_iff]
    exact id
  · intro x y
    rw [h]
    have he := ((names_iff q).mp h).2
    refine iSup_le fun t => iSup_le fun ht => iSup_le fun u => iSup_le fun hu => ?_
    rw [he t x (member_le ht), he u y (member_le hu)]

/-- Even exact evaluation, order reflection and every seed together
do not imply the application clause. -/
theorem extra_fails_application :
    ¬ ∀ x y, applyPacked (extra x) (extra y) ≤ names extra (app x y) :=
  fun hap => extra_ne_name (QuotationLaws.unique ⟨fun x => (extra_eval x).le,
    fun x y => (extra_flat x y).mp, hap⟩)

/-- Dropping reflection permits the constant empty semiset. -/
theorem empty_without_reflection :
    ∃ q : Behavior → Set Term,
      (∀ x, Completion.app (names q x) (embed EVAL) ≤ embed x) ∧
      (∀ x y, applyPacked (q x) (q y) ≤ names q (app x y)) ∧ names q ≠ name := by
  refine ⟨fun _ => ∅, fun x => ?_, fun x y => ?_, fun h => ?_⟩
  · simp [names, consume]
  · simp [applyPacked]
  · have he := (quotationLaws_iff _).mpr h
    exact Set.not_nonempty_empty (he.nonempty ⊥)

end Hstar.Semiset

namespace Hstar.Semiset

open Observation Observation.Behavior ClosedLambda Quoting
open Completion (embed)

private def tag (x : Behavior) : Behavior := lam1 (v0 ⋆ cst ⊥ ⋆ cst x)

private theorem tag_app (x y : Behavior) : app (tag x) y = app (app y ⊥) x := by
  simp only [tag, lam1_apply, Algebra.eval, eval_cst, Fin.cases_zero]
  rfl

private theorem tag_ne_bot (x : Behavior) : tag x ≠ ⊥ := by
  intro h
  have e := tag_app x Top.top
  rw [h, bot_apply, top_apply, top_apply] at e
  exact Behavior.bot_ne_top e

private def tagged (x : Behavior) : Set Term :=
  {t | (Algebra.denote t : Behavior) = ⊥ ∨ Algebra.denote t = tag x}

private theorem tagged_reflect (x y : Behavior) (h : names tagged x ≤ names tagged y) : x = y := by
  have ht : termOf (tag x) ∈ tagged x := Or.inr (denote_termOf _)
  have he := (pack_le_iff _ _).mp h ht
  simp only [tagged, Set.mem_ofPred_eq, denote_termOf, tag_ne_bot, false_or] at he
  have e := congrArg (fun z => app z falseSelector) he
  simpa only [tag_app, falseSelector_apply] using e

private theorem tagged_apply (x y : Behavior) :
    applyPacked (tagged x) (tagged y) ≤ names tagged (app x y) := by
  refine iSup_le fun t => iSup_le fun ht => iSup_le fun u => iSup_le fun hu => ?_
  have e : app (Algebra.denote t) (Algebra.denote u) = ⊥ := by
    rcases ht with h | h <;> rcases hu with k | k <;> simp only [h, k, tag_app, bot_apply]
  rw [e]
  exact pack_mono fun _ hm => Or.inl hm

/-- Even saturated names can distinguish every input while every pair
of spellings applies to bottom. The evaluation bound is independent. -/
theorem independent_eval :
    ∃ q : Behavior → Set Term,
      (∀ x y, names q x ≤ names q y → x = y) ∧
      (∀ x y, applyPacked (q x) (q y) ≤ names q (app x y)) ∧
      ¬ Completion.app (names q ⊥) (embed EVAL) ≤ embed ⊥ := by
  refine ⟨tagged, tagged_reflect, tagged_apply, ?_⟩
  rw [names, consume_pure]
  intro h
  have ht : termOf (tag ⊥) ∈ tagged ⊥ := Or.inr (denote_termOf _)
  have he := le_trans (le_iSup_of_le (termOf (tag ⊥)) (le_iSup_of_le ht le_rfl)) h
  rw [EVAL_quote, Completion.embed_le_iff, denote_termOf] at he
  exact tag_ne_bot _ (le_bot_iff.mp he)

end Hstar.Semiset
