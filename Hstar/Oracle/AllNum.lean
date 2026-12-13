module

import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Coupled
import Hstar.Oracle.FiniteRange
public import Hstar.A.CompletedPairs
public import Hstar.Oracle.Quoting
public import Hstar.PartrecCompiler
public import Hstar.TestableNat
public import Mathlib.Order.FixedPoints
import Hstar.Oracle.WellFounded

/-! # Covariant universal quantification with recursive calls -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.AllNum

open Hstar.ClosedLambda
open Hstar.PlotkinFlat (quote eqC eq_quote)
open Hstar.Quoting (CODE CODE_quote CODE_bot eq_top)
open Hstar.PartrecCompiler (num)
open Hstar.Plotkin (idB id_app idB_ne_bot)

local notation "ap" => Behavior.app
local notation "I" => embed idB
local notation "TOP" => (Top.top : Behavior)

/-- A free program takes the oracle as its first argument. -/
def run (x : Completion) (t : Term) := app (embed (Algebra.denote t)) x
def row (x : Completion) (t : Term) (n : ℕ) := app (run x t) (embed (num n))
def safe (x : Completion) (t : Term) := ∀ n, row x t n ≤ I
def passes (x : Completion) (t : Term) := ∀ n, I ≤ row x t n

open Classical in
def answer (x : Completion) (t : Term) : Behavior :=
  if safe x t then if passes x t then idB else ⊥ else TOP

theorem answer_mono {x y : Completion} (h : x ≤ y) (t : Term) :
    answer x t ≤ answer y t := by
  have hr (n : ℕ) : row x t n ≤ row y t n := app_mono (app_mono le_rfl h) le_rfl
  unfold answer
  by_cases hs : safe y t
  · have h' : safe x t := fun n => (hr n).trans (hs n)
    rw [ite_eq_left hs, ite_eq_left h']
    split
    next hp => rw [ite_eq_left (show passes y t from fun n => (hp n).trans (hr n))]
    next => exact _root_.bot_le
  · rw [ite_eq_right hs]
    exact _root_.le_top

open Behavior (rawSemi)
open Hstar.TestingLogic (IsSemi isSemi_rawSemi)

theorem answer_cast (x : Completion) (t : Term) : ap rawSemi (answer x t) = answer x t := by
  unfold answer
  split_ifs <;> first | exact QLess.rawSemi_bot | exact QLess.rawSemi_idB | exact QLess.rawSemi_top

def entry (t : Term) (a : Behavior) :=
  lam1 (cst rawSemi ⋆ (cst eqC ⋆ cst (quote t) ⋆ (cst CODE ⋆ v0) ⋆ cst a))

theorem entry_apply (t : Term) (a b : Behavior) :
    ap (entry t a) b = ap rawSemi (ap (ap (ap eqC (quote t)) (ap CODE b)) a) := by
  unfold entry
  beta

def step : Completion →o Completion where
  toFun x := ⨆ t, embed (entry t (answer x t))
  monotone' := by
    intro x y h
    apply iSup_mono
    intro t
    apply (embed_le_iff _ _).mpr
    apply Behavior.le_of_app_le
    intro b
    rw [entry_apply, entry_apply]
    exact Behavior.app_mono le_rfl (Behavior.app_mono le_rfl (answer_mono h t))

def oracle := step.lfp

theorem step_quote (x : Completion) (t : Term) :
    app (step x) (embed (quote t)) = embed (answer x t) := by
  change app (⨆ u, embed (entry u (answer x u))) _ = _
  rw [iSup_app_embed]
  apply le_antisymm
  · refine iSup_le fun u => ?_
    rw [app_embed, entry_apply, CODE_quote, eq_quote]
    split
    next h => subst u; rw [id_app, answer_cast]
    next => rw [Behavior.bot_apply, QLess.rawSemi_bot]; exact embed_bot_le _
  · apply le_iSup_of_le t
    rw [app_embed, entry_apply, CODE_quote, eq_quote, ite_eq_left rfl, id_app, answer_cast]

theorem query (t : Term) : app oracle (embed (quote t)) = embed (answer oracle t) := by
  exact (congrArg (fun x => app x (embed (quote t))) step.map_lfp.symm).trans (step_quote _ _)

theorem exact_iff (t : Term) :
    app oracle (embed (quote t)) = I ↔ ∀ n, row oracle t n = I := by
  rw [query, show ∀ a b, embed a = embed b ↔ a = b from fun _ _ => embedding.injective.eq_iff, answer]
  constructor
  · split
    next hs =>
      split
      next hp => exact fun _ n => le_antisymm (hs n) (hp n)
      next => exact fun h => (idB_ne_bot h.symm).elim
    next => exact fun h => (TestingLogic.Verdict.identity_ne_top h.symm).elim
  · intro h
    rw [ite_eq_left (show safe oracle t from fun n => (h n).le),
      ite_eq_left (show passes oracle t from fun n => (h n).ge)]

theorem on_error {b : Behavior} (h : ap CODE b = TOP) : app oracle (embed b) = embed TOP := by
  apply le_antisymm (le_embed_top _)
  rw [oracle, ← step.map_lfp]
  change _ ≤ app (⨆ t, embed (entry t (answer _ t))) _
  rw [iSup_app_embed]
  apply le_iSup_of_le Term.k
  rw [app_embed, entry_apply, h, eq_top, Behavior.top_apply, QLess.rawSemi_top]

theorem on_bot : app oracle (embed ⊥) = embed ⊥ := by
  apply le_antisymm _ (embed_bot_le _)
  rw [oracle, ← step.map_lfp]
  change app (⨆ t, embed (entry t (answer _ t))) _ ≤ _
  rw [iSup_app_embed]
  refine iSup_le fun t => ?_
  rw [app_embed, entry_apply, CODE_bot, PlotkinFlat.eq_bot, Behavior.bot_apply, QLess.rawSemi_bot]

private theorem semi_sup {ι : Sort*} (f : ι → Completion)
    (h : ∀ i, ∃ a, f i = embed a ∧ IsSemi a) : ∃ a, (⨆ i, f i) = embed a ∧ IsSemi a := by
  by_cases ht : ∃ i, f i = embed TOP
  · obtain ⟨i, hi⟩ := ht
    exact ⟨_, le_antisymm (le_embed_top _) (hi.ge.trans (le_iSup f i)), .inr (.inr rfl)⟩
  by_cases hi : ∃ i, f i = I
  · obtain ⟨i, he⟩ := hi
    refine ⟨idB, le_antisymm (iSup_le fun j => ?_) (he.ge.trans (le_iSup f i)), .inr (.inl rfl)⟩
    obtain ⟨a, ha, hb | hb | hb⟩ := h j
    · rw [ha, hb]; exact embed_bot_le _
    · rw [ha, hb]
    · exact (ht ⟨j, ha.trans (congrArg embed hb)⟩).elim
  refine ⟨⊥, le_antisymm (iSup_le fun j => ?_) (embed_bot_le _), .inl rfl⟩
  obtain ⟨a, ha, hb | hb | hb⟩ := h j
  · rw [ha, hb]
  · exact (hi ⟨j, ha.trans (congrArg embed hb)⟩).elim
  · exact (ht ⟨j, ha.trans (congrArg embed hb)⟩).elim

theorem semi (x : Completion) : app (embed rawSemi) (app oracle x) = app oracle x := by
  have h : app oracle x = ⨆ b : Below x, app oracle (embed b.val) :=
    le_antisymm (iSup_le fun a => iSup_le fun b => le_iSup_of_le b
      (embed_app_le a.property le_rfl)) (iSup_le fun b => app_mono le_rfl b.property)
  rw [h, semi_fixed_iff]
  apply semi_sup
  intro b
  rw [oracle, ← step.map_lfp]
  change ∃ a, app (⨆ t, embed (entry t (answer _ t))) _ = _ ∧ _
  rw [iSup_app_embed]
  apply semi_sup
  intro t
  rw [app_embed, entry_apply]
  exact ⟨_, rfl, isSemi_rawSemi _⟩

open TestingLogic.Testable (natTest natType)

def test := comp (embed natTest) (embed natType)
def eval (t : Term) := comp (run oracle t) (embed natType)

theorem reflect_rows (f : Completion) :
    (∀ n, app f (embed (num n)) = I) ↔
      test = app (app (embed (Algebra.denote .s)) test) (comp f (embed natType)) := by
  have ht (x : Behavior) : app test (embed x) = embed (Reach.valid x) := by
    rw [test, comp_apply, app_embed, app_embed]
    rfl
  have he (x : Behavior) : app (comp f (embed natType)) (embed x) = app f (embed (Reach.code x)) := by
    rw [comp_apply, app_embed]
    rfl
  constructor
  · intro h
    have eq (x : Behavior) : app test (embed x) =
        app (app (app (embed (Algebra.denote .s)) test) (comp f (embed natType))) (embed x) := by
      rw [subs_apply, ht, he]
      rcases Reach.cases_code x with hb | ⟨n, hi, hn⟩ | hh
      · rw [hb, bot_apply]
      · rw [hi, hn, identity_apply]; exact (h n).symm
      · rw [hh, top_apply]
    have lift (f g : Completion) (hh : ∀ x, app f (embed x) = app g (embed x)) : f ≤ g :=
      le_of_app_le fun x => iSup_le fun a => iSup_le fun b =>
        (embed_app_le a.property le_rfl).trans ((hh b.val).le.trans (app_mono le_rfl b.property))
    exact le_antisymm (lift _ _ eq) (lift _ _ fun x => (eq x).symm)
  · intro h n
    have hh := congrArg (fun f => app f (embed (num n))) h
    rw [subs_apply, ht, he, Reach.valid_num, Reach.code_num, identity_apply] at hh
    exact hh.symm

theorem reflect (t : Term) : app oracle (embed (quote t)) = I ↔
    test = app (app (embed (Algebra.denote .s)) test) (eval t) :=
  (exact_iff t).trans (reflect_rows _)

end Hstar.Observation.Completion.AllNum
