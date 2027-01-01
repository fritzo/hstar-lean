module

public import Hstar.KernelQuote.Action
import Hstar.Oracle.FiniteRange
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Pair.JoinObstruction
import Hstar.Semi
import Mathlib.Data.Set.Finite.Basic

/-! # A single equation recognizing a finite tree

Collect the evaluations at all matching trees. A single evaluation cannot
be a proper union of evaluations at distinguishable points. This works
even when the candidate is an arbitrary element of the completion.
-/

@[expose] public section
namespace Hstar.KernelQuote.TreeGuard

open Observation (Behavior Completion)
open Observation.Completion
open ClosedLambda
open ExprQuotient (denote matchTerm matchTerm_self matchTerm_ne)
local notation "val" => (Algebra.denote (D := Behavior))
local notation "v(" t ")" => embed (val t)
local infixl:70 " ◇ " => app
local infixl:70 " ▹ " => Term.app
local notation "P" => v(Term.continuation)
local notation "E" => v(Generate.allTrees)
local notation "I" => v(Term.identity)
local notation "K" => v(Term.k)
local notation "TOP" => embed (Top.top : Behavior)
local notation "B0" => embed (⊥ : Behavior)
local notation "M" => v(Action.matcher)
local notation "SEMI" => v(Term.semiCandidate)

def select := Expr.closeFin
  (.const .semiCandidate ⋆ (.const Action.matcher ⋆ v0 ⋆ v1) ⋆
    (.const .continuation ⋆ v0)).bindFin.bindFin

def collect := Generate.allTrees.comp select

theorem point (x f : Completion) : P ◇ x ◇ f = f ◇ x := by
  approximate_completion
  exact Behavior.continuation_apply _ _

theorem select_at (x t : Completion) :
    v(select) ◇ x ◇ t = SEMI ◇ (M ◇ t ◇ x) ◇ (P ◇ t) := by
  approximate_completion
  simp only [select,Expr.denote_closeFin,Expr.eval_bindFin_apply,Algebra.eval]
  rfl

theorem collect_at (x : Completion) : v(collect) ◇ x = E ◇ (v(select) ◇ x) := by
  approximate_completion
  exact KernelQuote.comp_apply _ _ _

theorem all_le (f z : Completion) :
    E ◇ f ≤ z ↔ ∀ t, f ◇ denote t ≤ z := by
  rw [app_right,iSup_le_iff]
  constructor
  · intro h t
    rw [ExprQuotient.denote,app_left]
    exact iSup_le fun i => (Generate.all_le _ _).mp (h i) t
  intro h i
  apply (Generate.all_le _ _).mpr
  intro t
  exact (embed_app_le i.property le_rfl).trans (h t)

theorem point_le (t : QuotedTree) : P ◇ denote t ≤ E := by
  apply le_of_app_le
  intro f
  rw [point]
  exact (all_le _ _).mp le_rfl t

theorem semi (x : Completion) :
    SEMI ◇ x = B0 ∨ SEMI ◇ x = I ∨ SEMI ◇ x = TOP := by
  have finite : (Set.range (Behavior.app Behavior.semiCandidate)).Finite := by
    refine (show Set.Finite ({⊥, val Term.identity, Top.top} : Set Behavior) by simp).subset ?_
    rintro _ ⟨y,rfl⟩
    exact Behavior.semiCandidate_range y
  rw [Behavior.denote_semiCandidate]
  obtain ⟨y,k⟩ := app_of_finite_range _ finite x
  rw [k]
  rcases Behavior.semiCandidate_range y.val with h|h|h
  · exact .inl (congrArg _ h)
  · exact .inr (.inl (congrArg _ h))
  exact .inr (.inr (congrArg _ h))

theorem match_at (t : QuotedTree) : M ◇ denote t = v(matchTerm t) := by
  change M ◇ embed (Behavior.quoteTree t) = _
  rw [app_embed,Action.match_at]

theorem tree (t : QuotedTree) : v(collect) ◇ denote t = P ◇ denote t := by
  rw [collect_at]
  have hit : v(select) ◇ denote t ◇ denote t = P ◇ denote t := by
    rw [select_at,match_at,matchTerm_self,app_embed,Behavior.denote_semiCandidate,
      Behavior.semiCandidate_identity,Completion.identity_apply]
  apply le_antisymm
  · rw [all_le]
    intro u
    by_cases h : t = u
    · subst u; exact hit.le
    rw [select_at,match_at,matchTerm_ne h,← bottom_embed,app_embed,
      Behavior.denote_semiCandidate,Behavior.semiCandidate_bot,bot_apply,bottom_embed]
    exact bot_le
  exact hit.ge.trans ((all_le _ _).mp le_rfl t)

private theorem nontrivial : ¬ I ≤ B0 :=
  fun h => Behavior.identity_ne_bot (le_bot_iff.mp ((embed_le_iff ..).mp h))

private theorem proper (x : Completion) : ¬ TOP ≤ P ◇ x := by
  intro h
  have e := app_mono h (le_refl B0)
  rw [top_apply,point,bot_apply] at e
  exact nontrivial ((le_embed_top _).trans e)

private theorem live (x : Completion) : ¬ P ◇ x ≤ B0 := by
  intro h
  have e := app_mono h (le_refl (K ◇ I))
  rw [bot_apply,point,k_apply] at e
  exact nontrivial e

/-- If a point above a tree cannot be distinguished from the enumeration
by any positive test, it is exactly that tree. -/
theorem maximal {x : Completion} {t : QuotedTree} (h : P ◇ x ≤ E)
    (lo : denote t ≤ x) : x = denote t := by
  let f := v(Term.s) ◇ v(matchTerm t) ◇ I
  have run (y : Completion) : f ◇ y = v(matchTerm t) ◇ y ◇ y := by
    unfold f
    rw [subs_apply,Completion.identity_apply]
  have hi : E ◇ f ≤ denote t := by
    rw [all_le]
    intro u
    rw [run]
    by_cases e : u = t
    · subst u; rw [matchTerm_self,Completion.identity_apply]
    rw [matchTerm_ne e,← bottom_embed,bot_apply,bottom_embed]
    exact bot_le
  have a := (app_mono h (le_refl f)).trans hi
  rw [point,run] at a
  have b := app_mono (app_mono (le_refl v(matchTerm t)) lo) (le_refl x)
  rw [matchTerm_self,Completion.identity_apply] at b
  exact le_antisymm (b.trans a) lo

theorem exact (x : Completion) :
    v(collect) ◇ x = P ◇ x ↔ ∃ t, x = denote t := by
  refine ⟨fun h => ?_,by rintro ⟨t,rfl⟩; exact tree t⟩
  rw [collect_at] at h
  have branch (t : QuotedTree) :
      v(select) ◇ x ◇ denote t = B0 ∨ v(select) ◇ x ◇ denote t = P ◇ denote t := by
    have b := (all_le _ _).mp h.le t
    rw [select_at] at b ⊢
    rcases semi (M ◇ denote t ◇ x) with k|k|k
    · left; rw [k,bot_apply]
    · right; rw [k,Completion.identity_apply]
    rw [k,top_apply] at b
    exact (proper x b).elim
  have bound : P ◇ x ≤ E := by
    rw [← h,all_le]
    intro t
    rcases branch t with b|b
    · rw [b,bottom_embed]; exact bot_le
    exact b.le.trans (point_le t)
  by_contra bad
  apply live x
  rw [← h,all_le]
  intro t
  rcases branch t with b|b
  · exact b.le
  have m := app_mono (b.ge.trans ((all_le _ _).mp h.le t)) (le_refl I)
  rw [point,point,Completion.identity_apply,Completion.identity_apply] at m
  exact (bad ⟨t,maximal bound m⟩).elim

end Hstar.KernelQuote.TreeGuard
