module

import Hstar.Oracle.Profile
import Hstar.Oracle.HyperarithmeticalSupport
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.Residual
import Hstar.Oracle.WellFounded

/-! # Pure additive tests can miss a failed accessibility judgment

A pure test detecting failure at a numeral would give a semidecidable
set of nodes, each with a child in the set. Existence of such a test
is arithmetical, whereas inaccessibility need not be.
-/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.Reach

open Hstar.EffectiveHierarchy Hstar.QLess Hstar.PartrecCompiler
open Profile (val val_app val_encode onto)
open Behavior (box)

local notation "BOT" => embed (⊥ : Behavior)

private def detects (t n : ℕ) := Behavior.app (val t) (box (num n)) ≠ ⊥

private theorem detects_arith : Arithmetical fun _ (p : ℕ × ℕ) => detects p.1 p.2 := by
  have h : Primrec fun p : ℕ × ℕ =>
      appIndex p.1 (appIndex (encodeTerm .box) (encodeTerm (numTerm p.2))) :=
    primrec_appIndex.comp Primrec.fst
      (primrec_appIndex.comp (Primrec.const _) (primrec_encodeNum.comp Primrec.snd))
  apply (Profile.hit_arith h (Primrec.const [])).congr
  intro _ p
  rw [Profile.hit_iff, Behavior.trace_iff_applyList_ne_bot, val_app, val_app,
    val_encode, val_encode, denote_numTerm]
  rfl

private def persists (r : ℕ → ℕ → Prop) (t : ℕ) :=
  ∀ n, detects t n → ∃ i, r i n ∧ detects t i

private theorem persists_arith {r : ℕ → ℕ → Prop} (hr : PrimrecRel r) :
    Arithmetical fun _ t => persists r t := by
  have h : Arithmetical fun _ (p : (ℕ × ℕ) × ℕ) => r p.2 p.1.2 :=
    Arithmetical.ofPrimrecPred (hr.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
  exact (detects_arith.imp
    (h.conj (detects_arith.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))).ex).all

private theorem missed {r : ℕ → ℕ → Prop} {root : ℕ → ℕ}
    (hr : PrimrecRel r) (hf : Primrec root)
    (ha : ∀ n, n ∈ Trees.tableIndex ↔ Acc r (root n)) :
    ∃ n, ¬ Acc r n ∧ ∀ t, persists r t → ¬ detects t n := by
  by_contra! h
  have har : Arithmetical fun _ n => n ∈ Trees.tableIndex := by
    have htest : Arithmetical fun _ (p : ℕ × ℕ) => persists r p.2 → ¬ detects p.2 (root p.1) :=
      ((persists_arith hr).comp Primrec.snd).imp
        (detects_arith.comp (Primrec.snd.pair (hf.comp Primrec.fst))).neg
    apply htest.all.congr
    intro _ n
    rw [ha]
    constructor
    · intro hn
      by_contra hbad
      obtain ⟨t, ht, hd⟩ := h _ hbad
      exact hn t ht hd
    intro hn t ht
    suffices ∀ i, Acc r i → ¬ detects t i from this _ hn
    intro i hi
    induction hi with
    | intro i _ ih =>
      intro hd
      obtain ⟨j, hj, hdj⟩ := ht i hd
      exact ih j hj hdj
  exact tableIndex_not_hyperarithmetical ⟨tableIndex_coanalytic,
    har.neg.allSequences.congr fun _ => by simp⟩

private theorem persists_of_test {e : Behavior} {r : ℕ → ℕ → Prop}
    (he : Trees.ComputesChild e r) (t : ℕ) (ht : Additive (embed (val t)))
    (hs : embed (val t) ≤ comp (embed (val t)) (embed (bind (transition e)))) :
    persists r t := by
  intro n hn
  by_contra! h
  let z := ruleStep Set.univ (embed (val t)) BOT
  have hz : embed (Behavior.app (transition e) (num n)) ≤ z := by
    apply (transition_le he n z).mpr
    intro i hi
    apply (ht.adjunction _ BOT).mp
    rw [app_embed, (not_ne_iff.mp (h i hi) : Behavior.app (val t) (box (num i)) = ⊥)]
  have le := app_mono hs (le_refl (embed (box (num n))))
  rw [comp_apply, app_embed, app_embed, bind_box] at le
  exact hn (le_antisymm ((embed_le_iff _ _).mp
    (le.trans ((ht.adjunction _ BOT).mpr hz))) _root_.bot_le)

/-- Even a pure additive transition and a single boxed numeral may need a
genuinely completed test in the negative direction of induction. -/
theorem pure_tests_incomplete :
    ∃ f x : Behavior, Additive (embed f) ∧
      ¬ embed x ≤ inductiveSup Set.univ (embed f) ∧
      ∀ h : Behavior, Additive (embed h) → embed h ≤ comp (embed h) (embed f) →
        Behavior.app h x = ⊥ := by
  obtain ⟨edge, root, he, hf, ha⟩ := tableIndex_coanalytic.has_computable_accessibility
  let r (i n : ℕ) := edge (Nat.pair n i) = true
  have hr : PrimrecRel r :=
    Primrec.eq.comp (he.comp (Primrec₂.natPair.comp Primrec.snd Primrec.fst)) (Primrec.const true)
  obtain ⟨e, hh⟩ := Trees.exists_computesChild he.to_comp
  obtain ⟨n, hn, hm⟩ := missed hr hf ha
  refine ⟨bind (transition e), box (num n), bind_additive _, ?_, ?_⟩
  · change ¬ embed (box (num n)) ≤ wellFoundedPart (transition e)
    rwa [wellFoundedPart_transition hh, mem_states]
  intro h ht hs
  obtain ⟨t, rfl⟩ := onto h
  exact not_ne_iff.mp (hm t (persists_of_test hh t ht hs))

end Hstar.Observation.Completion.Reach
