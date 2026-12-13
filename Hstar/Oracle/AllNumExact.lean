module

import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.Transfer
import Hstar.Oracle.FiniteRange
public import Hstar.ConvergenceUndecidable
public import Hstar.Oracle.AllNum
public import Hstar.Oracle.EffectiveTree
import Hstar.Oracle.AllNumLower
import Hstar.Oracle.AllNumUpper

/-! # Exact success with possible errors is a difference of coanalytic predicates -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.AllNum

open Hstar.ClosedLambda Hstar.EffectiveHierarchy Hstar.QLess
open Hstar.PartrecCompiler (num numTerm denote_numTerm encodeTerm primrec_encodeNum)
open Hstar.PlotkinFlat (quote)
open Hstar.Quoting (quoteTerm denote_quoteTerm)
open Hstar.Plotkin (idB idB_ne_bot)

local notation "ap" => Behavior.app
local notation "I" => embed idB
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => (Top.top : Behavior)

def Exact (p : ℕ → Prop) := ∃ t : ℕ → Term, (Primrec fun n => encodeTerm (t n)) ∧
  ∀ n, app oracle (embed (quote (t n))) = I ↔ p n

private def combine (a b : Behavior) := lam3 (cst (Algebra.denote .j) ⋆
  (v1 ⋆ (cst a ⋆ v2)) ⋆ (v1 ⋆ (cst b ⋆ v2) ⋆ cst TOP))

private theorem combine_row (a b : Behavior) (n i : ℕ) :
    row oracle (.app (termOf (combine a b)) (numTerm n)) i =
      app oracle (embed (ap a (num n))) ⊔ app (app oracle (embed (ap b (num n)))) (embed TOP) := by
  generalize oracle = o
  change app (app (embed (ap (Algebra.denote (termOf _)) (Algebra.denote (numTerm n)))) o) _ = _
  rw [denote_termOf, denote_numTerm]
  approximate_completion
  unfold combine
  simp only [lam3_apply, Algebra.eval, eval_cst]
  exact Behavior.j_apply _ _

private theorem distinguish (x : Completion) (h : app (embed Behavior.rawSemi) x = x) :
    x = I ↔ [] ∈ x.carrier ∧ [Code.ofTerm (termOf (⊥ : Behavior))] ∉ x.carrier := by
  have hi : [] ∈ idB.traces := by
    rw [Behavior.nil_mem_traces_iff, Plotkin.id_app]
    exact Behavior.nil_mem_traces_top
  obtain ⟨a, rfl, ha | ha | ha⟩ := (semi_fixed_iff _).mp h
  · rw [ha]
    exact iff_of_false (fun hh => idB_ne_bot (embedding.injective hh.symm))
      (by simp [mem_embed, Behavior.traces_bot])
  · rw [ha]
    simp [mem_embed, hi, ← Behavior.mem_traces_app, ← Behavior.denote_eq, denote_termOf,
      Plotkin.id_app, Behavior.traces_bot]
  · rw [ha]
    exact iff_of_false (fun hh => TestingLogic.Verdict.identity_ne_top (embedding.injective hh.symm))
      (by simp [mem_embed, ← Behavior.mem_traces_app, Behavior.top_apply, Behavior.nil_mem_traces_top])

theorem exact_class (p : ℕ → Prop) : Exact p ↔
    ∃ u v : ℕ → Prop, Coanalytic u ∧ Coanalytic v ∧ ∀ n, p n ↔ u n ∧ ¬ v n := by
  classical
  constructor
  · rintro ⟨t, ht, h⟩
    have hm : Primrec fun n => encodeTerm (.app .box (quoteTerm (t n))) := by
      simpa only [quoteIndex_encode] using!
        (primrec_appIndex.comp (Primrec.const (encodeTerm .box)) (primrec_quoteIndex.comp ht))
    have obs (xs : List Term) : Coanalytic fun n =>
        xs.map Code.ofTerm ∈ (app oracle (embed (quote (t n)))).carrier := by
      apply (coanalytic hm (a := fun _ => xs) (Primrec.const _)).congr
      intro n
      have he (x : Completion) : app (embed (Behavior.box (quote (t n)))) x =
          app x (embed (quote (t n))) := by
        approximate_completion
        exact Behavior.box_apply _ _
      change _ ∈ (app (embed (Behavior.box (Algebra.denote (quoteTerm (t n))))) oracle).carrier ↔ _
      rw [denote_quoteTerm, he]
    exact ⟨_, _, obs [], obs [termOf (⊥ : Behavior)], fun n =>
      (h n).symm.trans (distinguish _ (semi _))⟩
  · rintro ⟨u, v, hu, hv, h⟩
    obtain ⟨a, ha⟩ := answers hu
    obtain ⟨b, hb⟩ := answers hv
    refine ⟨fun n => .app (termOf (combine a b)) (numTerm n),
      primrec_appIndex.comp (Primrec.const _) primrec_encodeNum, fun n => ?_⟩
    rw [exact_iff, h]
    simp only [combine_row, ha, hb]
    have htop : embed TOP ≠ I := fun hh => TestingLogic.Verdict.identity_ne_top
      (embedding.injective hh.symm)
    have hbot : BOT ≠ I := fun hh => idB_ne_bot (embedding.injective hh.symm)
    by_cases hvn : v n
    · rw [ite_eq_left hvn, identity_apply, sup_eq_right.mpr (le_embed_top _)]
      simp [htop, hvn]
    · rw [ite_eq_right hvn, bot_apply, sup_eq_left.mpr (embed_bot_le _)]
      split <;> simp_all

end Hstar.Observation.Completion.AllNum
