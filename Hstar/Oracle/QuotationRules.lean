module

public import Hstar.Oracle.SemisetConsumer

/-! # What determines quotation on packed sets of syntax trees? -/

@[expose] public noncomputable section

namespace Hstar.Semiset

open Observation Observation.Behavior PlotkinFlat Quoting ClosedLambda
open Completion (embed)

theorem represents_iff_expand (s : Set Term) (x : Behavior) :
    Represents s x ↔ Completion.app (pack s) (sem expand) = name x := by
  constructor
  · intro h
    refine h.consume_eq fun t ht => ?_
    rw [expand_apply, ht]
  · rw [consume_expand, name, le_antisymm_iff, pack_le_iff, pack_le_iff]
    rintro ⟨h, h'⟩
    obtain ⟨t, ht, _⟩ := h' (show termOf x ∈ _ from denote_termOf x)
    exact ⟨⟨t, ht⟩, fun _ hu => h (subset_saturate _ hu)⟩

/-- A sample represents exactly one given behavior iff all extensional
clients agree with its full name. One fixed client suffices to check it. -/
theorem represents_iff_consumers (s : Set Term) (x : Behavior) :
    Represents s x ↔ ∀ f, Extensional f →
      Completion.app (pack s) f = Completion.app (name x) f := by
  refine ⟨fun hs _ hf => hf.partial_eq hs, fun h => (represents_iff_expand s x).mpr ?_⟩
  rw [h _ expand_extensional]
  exact (represents_iff_expand _ _).mp (represents_full x)

/-- The packed interpretation of one proposed unary quotation function. -/
def names (q : Behavior → Set Term) (x : Behavior) := pack (q x)

theorem atom_le_iff (t : Term) (s : Set Term) :
    embed (box (quote t)) ≤ pack s ↔ t ∈ s := by
  rw [← pack_singleton, pack_le_iff, Set.singleton_subset_iff]

/-- In the packed model, one introduction and one elimination rule
characterize the full unary quotation function. -/
theorem names_iff (q : Behavior → Set Term) :
    names q = name ↔
      (∀ t, embed (box (quote t)) ≤ names q (Algebra.denote t)) ∧
      (∀ t x, embed (box (quote t)) ≤ names q x → (Algebra.denote t : Behavior) = x) := by
  constructor
  · intro h
    rw [h]
    exact ⟨fun _ => member_le rfl, fun t _ ht => (atom_le_iff t _).mp ht⟩
  · rintro ⟨introRule, elimRule⟩
    funext x
    refine le_antisymm (pack_mono fun t ht => elimRule t x (member_le ht)) ?_
    refine iSup_le fun t => iSup_le fun ht => ?_
    rw [← show Algebra.denote t = x from ht]
    exact introRule t

/-- Adding one fixed bottom spelling everywhere is invisible to evaluation. -/
def extra (x : Behavior) : Set Term :=
  insert QLess.botTerm {t | Algebra.denote t = x}

theorem extra_seed (t : Term) :
    embed (box (quote t)) ≤ names extra (Algebra.denote t) := member_le (Or.inr rfl)

theorem extra_eval (x : Behavior) :
    Completion.app (names extra x) (embed EVAL) = embed x := by
  rw [names, consume_pure]
  refine le_antisymm (iSup_le fun t => iSup_le fun ht => ?_) ?_
  · rw [EVAL_quote, Completion.embed_le_iff]
    rcases ht with rfl | ht
    · rw [QLess.botTerm, denote_termOf]
      exact bot_le
    · exact (show Algebra.denote t = x from ht).le
  · refine le_iSup_of_le (termOf x) (le_iSup_of_le (Or.inr (denote_termOf x)) ?_)
    rw [EVAL_quote, denote_termOf]

/-- Use two distinct spellings so at least one is not the added tree. -/
private theorem other_spelling (x : Behavior) : ∃ t : Term, t ≠ QLess.botTerm ∧
    (Algebra.denote t : Behavior) = x := by
  by_cases h : termOf x = QLess.botTerm
  · refine ⟨.app .identity (termOf x), ?_, ?_⟩
    · rw [← h]
      exact fun he => by have := congrArg sizeOf he; simp at this
    · change app Plotkin.idB (Algebra.denote (termOf x)) = x
      rw [Plotkin.id_app, denote_termOf]
  · exact ⟨_, h, denote_termOf x⟩

theorem extra_flat (x y : Behavior) : names extra x ≤ names extra y ↔ x = y := by
  rw [names, names, pack_le_iff]
  refine ⟨fun h => ?_, by rintro rfl; exact Set.Subset.rfl⟩
  obtain ⟨t, ht, he⟩ := other_spelling x
  exact he.symm.trans ((h (show t ∈ extra x from Or.inr he)).resolve_left ht)

theorem extra_ne_name : names extra ≠ name := by
  intro h
  have he : embed (box (quote QLess.botTerm)) ≤ names extra Plotkin.idB := member_le (Or.inl rfl)
  rw [h, name, atom_le_iff] at he
  change (Algebra.denote (termOf ⊥) : Behavior) = Plotkin.idB at he
  rw [denote_termOf] at he
  exact Plotkin.idB_ne_bot he.symm

end Hstar.Semiset
