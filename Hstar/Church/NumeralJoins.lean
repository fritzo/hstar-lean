module

import Hstar.TypeExamples
public import Hstar.Church.NumeralCast

/-!
# Joins below Church successors are necessary

A fixed Church tree with an internal join has a successful observation
that no finite join of join-free Church trees below it can retain.
The observing iterator distinguishes one joined argument from the two
alternatives supplied separately.
-/

@[expose] public section

namespace Hstar.ChurchNumeral

open Observation (Behavior Context)
open Observation.Behavior

inductive Tree.JoinFree : Tree → Prop
  | bot : JoinFree .bot
  | top : JoinFree .top
  | zero : JoinFree .zero
  | succ {t} : JoinFree t → JoinFree (.succ t)

def treeJoin : List Tree → Behavior
  | [] => ⊥
  | t :: ts => t.term.denote Fin.elim0 ⊔ treeJoin ts

def JoinFreeTreeCover (f : Behavior) : Prop :=
  ∀ c : Context, c.act f ≠ ⊥ → ∃ ts : List Tree,
    (∀ t ∈ ts, t.JoinFree) ∧ treeJoin ts ≤ f ∧ c.act (treeJoin ts) ≠ ⊥

/-- The internal choice is passed to the iterator as one argument. -/
def internalJoin : Tree := .succ (.join .zero (.succ .bot))

private def mixedIteratorTerm : Term := .join (.app .k (.app .k .identity)) .boxJoinProbe
private def mixedIterator : Behavior := Algebra.denote mixedIteratorTerm

private theorem mixedIterator_apply (x : Behavior) :
    app mixedIterator x = falseSelector ⊔ app (app x (app (app x ⊥) ⊤)) ⊥ := by
  change app (app (app (Algebra.denote .j) (app (Algebra.denote .k) falseSelector))
    (Algebra.denote .boxJoinProbe)) x = _
  rw [Observation.Behavior.j_apply, sup_app, k_apply, boxJoinProbe_apply]

private theorem mixedIterator_bot : app mixedIterator ⊥ = falseSelector := by
  simp only [mixedIterator_apply, bot_apply, sup_bot_eq]

private theorem mixedIterator_k : app mixedIterator (Algebra.denote .k) = falseSelector := by
  rw [mixedIterator_apply, k_apply, k_apply, sup_bot_eq]

private theorem mixedIterator_false : app mixedIterator falseSelector = falseSelector := by
  simp only [mixedIterator_apply, falseSelector_apply, sup_bot_eq]

private theorem mixedIterator_j : app mixedIterator (Algebra.denote .j) = ⊤ := by
  simp only [mixedIterator_apply, Observation.Behavior.j_apply, sup_bot_eq, sup_top_eq]

private def atArgs (t : Tree) (h x : Behavior) : Behavior :=
  app (app (t.term.denote Fin.elim0) h) x

private theorem atArgs_succ (t : Tree) (h x : Behavior) :
    atArgs (.succ t) h x = app h (atArgs t h x) := by
  rw [atArgs, atArgs, Tree.term_apply, Tree.term_apply]
  rfl

private theorem internalJoin_apply (h x : Behavior) :
    atArgs internalJoin h x = app h (x ⊔ app h ⊥) := by
  rw [atArgs, Tree.term_apply]
  change app h (x ⊔ app h (Algebra.denote .bottom)) = _
  rw [denote_bottom]

private theorem joinFree_mixed_cases {t : Tree} (ht : t.JoinFree)
    (hb : atArgs t (Algebra.denote .identity) ⊥ ≤ ⊥) :
    atArgs t mixedIterator (Algebra.denote .k) = ⊥ ∨
      atArgs t mixedIterator (Algebra.denote .k) = Algebra.denote .k ∨
      atArgs t mixedIterator (Algebra.denote .k) = falseSelector := by
  induction ht with
  | bot => exact Or.inl (Tree.term_apply .bot _ _ |>.trans denote_bottom)
  | zero => exact Or.inr (Or.inl (Tree.term_apply .zero _ _))
  | top =>
    have he : atArgs .top (Algebra.denote .identity) ⊥ = ⊤ :=
      (Tree.term_apply .top (Algebra.denote .identity) ⊥).trans denote_top
    rw [he] at hb
    exact False.elim (not_le_of_gt bot_lt_top hb)
  | succ _ ih =>
    rw [atArgs_succ, Observation.Behavior.identity_apply] at hb
    rw [atArgs_succ]
    refine Or.inr (Or.inr ?_)
    rcases ih hb with h | h | h
    · rw [h, mixedIterator_bot]
    · rw [h, mixedIterator_k]
    · rw [h, mixedIterator_false]

private theorem treeJoin_slice_bound (ts : List Tree)
    (ht : ∀ t ∈ ts, t.JoinFree) (hle : treeJoin ts ≤ internalJoin.term.denote Fin.elim0) :
    app (app (treeJoin ts) mixedIterator) (Algebra.denote .k) ≤ Algebra.denote .j := by
  induction ts with
  | nil => rw [treeJoin, bot_apply, bot_apply]; exact _root_.bot_le
  | cons t ts ih =>
    change app (app (t.term.denote Fin.elim0 ⊔ treeJoin ts) mixedIterator)
      (Algebra.denote .k) ≤ Algebra.denote .j
    rw [sup_app, sup_app]
    refine sup_le ?_ (ih (fun u hu => ht u (List.mem_cons_of_mem _ hu)) (le_sup_right.trans hle))
    have hb : atArgs t (Algebra.denote .identity) ⊥ ≤ ⊥ := by
      apply (app_mono (app_mono (le_sup_left.trans hle) le_rfl) le_rfl).trans
      change atArgs internalJoin (Algebra.denote .identity) ⊥ ≤ ⊥
      rw [internalJoin_apply, Observation.Behavior.identity_apply,
        Observation.Behavior.identity_apply, sup_idem]
    rcases joinFree_mixed_cases (ht t List.mem_cons_self) hb with h | h | h
    · exact h.trans_le _root_.bot_le
    · exact h.trans_le k_le_join
    · exact h.trans_le false_le_join

/-- P4 needs to allow joins under successors. Its variant using only finite
joins of join-free trees fails even at a finite fixed point. -/
theorem internalJoin_counterexample :
    app raw (internalJoin.term.denote Fin.elim0) = internalJoin.term.denote Fin.elim0 ∧
      internalJoin.term.denote Fin.elim0 ≠ ⊤ ∧
      ¬ JoinFreeTreeCover (internalJoin.term.denote Fin.elim0) := by
  refine ⟨internalJoin.raw_fixes, ?_, ?_⟩
  · intro ht
    have he := internalJoin_apply (Algebra.denote .identity) ⊥
    rw [atArgs, ht, top_apply, top_apply, Observation.Behavior.identity_apply,
      Observation.Behavior.identity_apply, sup_idem] at he
    exact _root_.top_ne_bot he
  · intro hc
    let c : Context := .appLeft (.appLeft (.appLeft (.appLeft .hole (.ofTerm mixedIteratorTerm))
      .k) .bot) .bot
    have he (f : Behavior) :
        c.act f = app (app (app (app f mixedIterator) (Algebra.denote .k)) ⊥) ⊥ := by
      simp only [c, Context.act, mixedIterator, denote_eq]
      rfl
    have ho : c.act (internalJoin.term.denote Fin.elim0) ≠ ⊥ := by
      rw [he, ← atArgs, internalJoin_apply, mixedIterator_bot, k_sup_false,
        mixedIterator_j, top_apply, top_apply]
      exact _root_.top_ne_bot
    obtain ⟨ts, ht, hle, hn⟩ := hc c ho
    have hz := app_mono (app_mono (treeJoin_slice_bound ts ht hle)
      (le_refl (⊥ : Behavior))) (le_refl (⊥ : Behavior))
    rw [Observation.Behavior.j_apply, sup_idem] at hz
    exact hn (le_antisymm ((he _).le.trans hz) _root_.bot_le)

end Hstar.ChurchNumeral
