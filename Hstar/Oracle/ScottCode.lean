module

public import Hstar.Oracle.ScottSyntax
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Mathlib.Data.Set.Finite.Basic
import Hstar.Oracle.FiniteRange
public import Hstar.Oracle.CompletedApplication
import Hstar.Oracle.Total
import Mathlib.Tactic.Bound.Init

/-! # Exact total Scott syntax and envelope rejection in the completion -/

@[expose] public noncomputable section

namespace Hstar.Observation.Completion.Structural

open ScottTree
local notation "ap" => Behavior.app
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "TOP" => (Top.top : Behavior)

def CODE := ScottTree.cast alphabet
def check := ScottTree.test alphabet
def TESTCODE := Algebra.comp check CODE
def envelope := Behavior.inl TOP ⊔ Behavior.inr TOP

theorem cast_code (t : Term) : ap CODE (tree t) = tree t :=
  ((data alphabet).total_encode (toTree t)).1

theorem testcode_code (t : Term) : ap TESTCODE (tree t) = I := by
  rw [TESTCODE, Behavior.comp_apply, cast_code]
  exact ((data alphabet).total_encode (toTree t)).2

theorem discrete (t u : Term) (h : tree t ≤ tree u) : t = u := by
  have hh := Behavior.app_mono (le_refl (ap eqCode (tree t))) h
  by_contra hn
  rw [eq_code, eq_code, ite_eq_left rfl, ite_eq_right hn] at hh
  exact Plotkin.idB_ne_bot (le_bot_iff.mp hh)

theorem total_iff (x : Completion) :
    app (embed CODE) x = x ∧ app (embed check) x = embed I ↔ ∃ t, x = embed (tree t) := by
  have hd (a b) (h : (data alphabet).encode a ≤ (data alphabet).encode b) : a = b := by
    obtain ⟨t, rfl⟩ := onto a
    obtain ⟨u, rfl⟩ := onto b
    exact congrArg toTree (discrete _ _ h)
  refine ((data alphabet).completed_total_iff hd x).trans ?_
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨t, rfl⟩ := onto a
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨toTree t, rfl⟩

theorem extensive (x : Completion) : x ≤ app (embed CODE) x := by
  approximate_completion
  exact (data alphabet).isClosure.extensive _

theorem idem (x : Completion) :
    app (embed CODE) (app (embed CODE) x) = app (embed CODE) x := by
  approximate_completion
  exact (data alphabet).isClosure.idempotent _

theorem testcode_apply (x : Completion) :
    app (embed TESTCODE) x = app (embed check) (app (embed CODE) x) := by
  approximate_completion
  exact Behavior.comp_apply _ _ _

theorem passing (x : Completion) :
    app (embed TESTCODE) x = embed I ↔ ∃ t, app (embed CODE) x = embed (tree t) := by
  rw [testcode_apply, ← total_iff, and_iff_right (idem _)]

theorem bot : ap CODE ⊥ = ⊥ := by
  rw [CODE, cast_iff, shape_iff, test_bot, Behavior.bot_apply]
  exact ⟨.inr (.inl rfl), le_rfl⟩

theorem error (x : Completion) :
    app (embed TESTCODE) x = embed TOP ↔ app (embed CODE) x = embed TOP := by
  constructor
  · intro h
    have hl : app (app (embed TESTCODE) x) (embed ⊥) ≤ app (embed CODE) x := by
      approximate_completion
      rw [TESTCODE, Behavior.comp_apply]
      exact ((cast_iff alphabet _).mp ((data alphabet).isClosure.idempotent _)).2
    rw [h, top_apply] at hl
    exact le_antisymm (le_embed_top _) hl
  · intro h
    rw [testcode_apply, h, app_embed, check, test_top]

theorem cases_code (x : Completion) :
    app (embed TESTCODE) x = embed ⊥ ∨ (∃ t, app (embed CODE) x = embed (tree t)) ∨
    app (embed CODE) x = embed TOP := by
  rw [← passing, ← error, testcode_apply]
  have hf : (Set.range (ap check)).Finite := by
    refine (show Set.Finite ({⊥, I, TOP} : Set Behavior) by simp).subset ?_
    rintro _ ⟨y, rfl⟩
    exact (ScottTree.isTest alphabet).isSemi y
  obtain ⟨w, hw⟩ := app_of_finite_range check hf (app (embed CODE) x)
  rw [hw]
  rcases (ScottTree.isTest alphabet).isSemi w.val with h | h | h
  · exact .inl (congrArg embed h)
  · exact .inr (.inl (congrArg embed h))
  · exact .inr (.inr (congrArg embed h))

theorem cast_clash {t u : Term} (h : t ≠ u) :
    ap CODE (tree t ⊔ tree u) = TOP := by
  let x := embed (tree t ⊔ tree u)
  have hl : embed (tree t) ≤ x := (embed_le_iff _ _).mpr le_sup_left
  have hr : embed (tree u) ≤ x := (embed_le_iff _ _).mpr le_sup_right
  rcases cases_code x with hb | ⟨v, hv⟩ | ht
  · have he := app_mono (le_refl (embed TESTCODE)) hl
    rw [hb, app_embed, testcode_code, embed_le_iff] at he
    exact (Plotkin.idB_ne_bot (le_bot_iff.mp he)).elim
  · have hv' := (extensive x).trans_eq hv
    exact (h ((discrete t v ((embed_le_iff _ _).mp (hl.trans hv'))).trans
      (discrete u v ((embed_le_iff _ _).mp (hr.trans hv'))).symm)).elim
  · rw [show x = embed _ from rfl, app_embed] at ht
    exact embedding.injective ht

theorem reject_outside {x : Completion} (h : ¬ x ≤ embed envelope) :
    app (embed CODE) x = embed TOP := by
  by_contra hn
  apply h
  rw [← iSup_embed_below x]
  refine iSup_le fun y => (embed_le_iff _ _).mpr ((data alphabet).isClosure.extensive y.val |>.trans ?_)
  have he := ((cast_iff alphabet _).mp ((data alphabet).isClosure.idempotent y.val)).1
  rcases (shape_iff alphabet _).mp he with ht | hb | ⟨u, hu, _⟩ | ⟨v, hv, _⟩
  · exact (hn (le_antisymm (le_embed_top _) ((congrArg embed ht).ge.trans
      (embed_app_le (le_refl (embed CODE)) y.property)))).elim
  · rw [hb]; exact _root_.bot_le
  · rw [hu]
    exact le_sup_of_le_left (Behavior.app_mono (le_refl (Algebra.denote .inl)) _root_.le_top)
  · rw [hv]
    exact le_sup_of_le_right (Behavior.app_mono (le_refl (Algebra.denote .inr)) _root_.le_top)

end Hstar.Observation.Completion.Structural
